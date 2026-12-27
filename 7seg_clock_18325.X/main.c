// PIC16F18325 / XC8, C board, DHT11 on RA2. PICkit Basic UART time sync.
// CPU: internal HFINTOSC 32 MHz. RTC: two-pin 32.768 kHz crystal ONLY.
// Reset time 12:00:00. SW1: HH:MM -> MM:SS -> MMDD -> deg C -> %RH -> OFF.
#include <xc.h>
#include <stdint.h>
#include <stdbool.h>

#ifndef _16F18325
#error "Select PIC16F18325 in MPLAB X or use -mcpu=16F18325."
#endif

#pragma config FEXTOSC = OFF, RSTOSC = HFINT32, CLKOUTEN = OFF, FCMEN = OFF
#pragma config WDTE = OFF, MCLRE = ON, LVP = ON, PWRTE = ON
#define _XTAL_FREQ 32000000UL

// CdS calibration (10-bit ADC on RC3). HIGHER readings mean DARKER.
// Sample about every 100 ms. These starting values depend on the enclosure.
#define CDS_OFF_ADC      970u  // >= for 10 consecutive samples: blank
#define CDS_ON_ADC       920u  // <= for  3 consecutive samples: wake
#define CDS_OFF_SAMPLES   10u
#define CDS_ON_SAMPLES     3u
#define DARK_WAKE_SECONDS 10u  // Approximate hold time after releasing SW1
#define DARK_WAKE_LEVEL    1u  // TM1637 brightness during a dark-room wake
#if DARK_WAKE_SECONDS < 1 || DARK_WAKE_SECONDS > 6553 || DARK_WAKE_LEVEL < 1 || DARK_WAKE_LEVEL > 8
#error "Use DARK_WAKE_SECONDS 1..6553 and DARK_WAKE_LEVEL 1..8"
#endif
#if CDS_ON_ADC >= CDS_OFF_ADC || CDS_OFF_ADC > 1023u
#error "Require 0 <= CDS_ON_ADC < CDS_OFF_ADC <= 1023"
#endif
#if CDS_ON_SAMPLES < 1 || CDS_OFF_SAMPLES < 1 || CDS_ON_SAMPLES > 255 || CDS_OFF_SAMPLES > 255
#error "CdS confirmation counts must fit in 1..255"
#endif

#define CLK LATCbits.LATC1       // pin 9: TM1637 CLK
#define DIO TRISCbits.TRISC0     // pin 10: output low or high impedance
#define SW_DOWN (PORTCbits.RC2 == 0)  // pin 8
#define DATA PORTAbits.RA2       // pin 11: DHT11 DATA with external pull-up
#define RELEASE TRISAbits.TRISA2
#define WAIT() __delay_us(40)

enum display_mode { HOUR_MINUTE, MINUTE_SECOND, MONTH_DAY, TEMPERATURE, HUMIDITY, OFF_MODE };
enum { SEG_C=0x39, SEG_H=0x76, SEG_E=0x79, SEG_R=0x50, DASH=0x40 };
enum { DHT_OK=0, DHT_WAIT=1, DHT_NO_REPLY=2, DHT_TIMEOUT=3, DHT_INVALID=4 };

typedef struct {
    uint8_t hour, minute, second;
    uint8_t century, year, month, day; // Year is CCYY. Month 0 means unsynced.
} clock_time;

static volatile clock_time rtc = {12, 0, 0, 0, 0, 0, 0};
static volatile uint8_t crystal_ready = 0;

static void timer1_init(void)
{
    INTCONbits.GIE = 0;
    PIE1bits.TMR1IE = 0;
    T1CON = 0;
    T1GCON = 0;                 // No gate
    OSCCON3bits.SOSCBE = 0;    // Crystal, not a logic-level clock input
    OSCENbits.SOSCEN = 1;
    T1CONbits.TMR1CS = 2;      // External source
    T1CONbits.T1SOSC = 1;      // SOSCI (RA5, 2) and SOSCO (RA4, 3)
    T1CONbits.T1CKPS = 0;      // 1:1
    T1CONbits.T1SYNC = 0;      // Synchronized, CPU stays awake

    // DS40001795H p. 286: allow 1024 crystal cycles to settle.
    TMR1H = 0xFC;
    TMR1L = 0;
    PIR1bits.TMR1IF = 0;
    PIE1bits.TMR1IE = 1;
    INTCONbits.PEIE = 1;
    INTCONbits.GIE = 1;
    T1CONbits.TMR1ON = 1;
}

// PICkit Basic VCOM: PIC RC4 TX (6) -> pin 7, pin 8 -> PIC RC5 RX (5).
// Keep Timer1 as the only timebase. No blocking serial I/O in interrupts.
static volatile uint8_t revision, identify, ack_pending, time_fault;
static uint8_t rx_pos, rx_age, rx_size;
enum { CC, YY, MO, DD, HH, MI, SS };
static uint8_t fields[7];  // Each element holds one decimal pair.

// Use 8-bit arithmetic to keep the ISR short. Year 00 is a leap year
// only when the century itself is divisible by four (e.g. 2000, not 2100).
static uint8_t month_days(uint8_t cc, uint8_t yy, uint8_t month)
{
    if (month == 2u) {
        uint8_t leap = (uint8_t)(((yy ? yy : cc) & 3u) == 0u);
        return (uint8_t)(28u + leap);
    }
    if (month == 4u || month == 6u || month == 9u || month == 11u) return 30;
    return 31;
}

static void midnight(void)
{
    if (!rtc.month) return;
    if (++rtc.day <= month_days(rtc.century, rtc.year, rtc.month)) return;
    rtc.day = 1;
    if (++rtc.month <= 12u) return;
    rtc.month = 1;
    if (++rtc.year < 100u) return;
    rtc.year = 0;
    if (++rtc.century >= 100u) {
        rtc.century = rtc.month = rtc.day = 0; // Beyond 9999: resync required.
    }
}

static void uart_init(void)
{
    // DS40001795H: PPS is unlocked at power-on, before GIE is enabled.
    LATCbits.LATC4 = 1;
    RC4PPS = 0x14;              // TX/CK
    RXPPS = 0x15;               // RX/DT from RC5
    BAUD1CON = 0;
    BAUD1CONbits.BRG16 = 1;
    SP1BRGH = 3;
    SP1BRGL = 64;               // SPBRG=832; 32 MHz/(4*833) = 9603.84
    TX1STA = 0x24;              // TXEN, asynchronous, BRGH
    RC1STA = 0x90;              // SPEN, CREN, 8 bits
    TRISCbits.TRISC4 = 0;
    PIE1bits.RCIE = 1;
}

static void sync_byte(uint8_t c)
{
    // '@?' asks for date support; older hosts still identify with '?'.
    if (c == '@') {
        rx_pos = 0xFF;
        rx_age = 0;
        return;
    }
    if (c == '?') {
        if (!identify) identify = (rx_pos == 0xFFu) ? 2u : 1u;
        rx_pos = 0;
        return;
    }
    if (c == 'D' || c == 'T') {
        rx_size = (c == 'D') ? 14u : 6u;  // DYYYYMMDDhhmmss or Thhmmss
        rx_pos = 1;
        rx_age = 0;
        return;
    }
    if (!rx_pos) return;
    if (rx_pos == 0xFFu) { rx_pos = 0; return; }
    if (rx_pos <= rx_size) {
        if (c < '0' || c > '9') { rx_pos = 0; return; }
        uint8_t d = (uint8_t)(c - '0');
        uint8_t pair = (uint8_t)((rx_pos - 1u) >> 1);
        if (rx_size == 6u) pair += HH;
        if (rx_pos & 1u) fields[pair] = (uint8_t)(10u * d);
        else fields[pair] += d;
        ++rx_pos;
        return;
    }
    if (rx_pos == rx_size + 1u && c == '\r') { ++rx_pos; return; }
    rx_pos = 0;
    if (c != '\n' || fields[HH] >= 24u || fields[MI] >= 60u ||
        fields[SS] >= 60u || !crystal_ready || time_fault) return;
    if (rx_size == 14u) {
        if (!(fields[CC] | fields[YY]) || !fields[MO] || fields[MO] > 12u ||
            !fields[DD] || fields[DD] > month_days(fields[CC],fields[YY],fields[MO]))
            return;
        rtc.century = fields[CC];
        rtc.year = fields[YY];
        rtc.month = fields[MO];
        rtc.day = fields[DD];
    }

    // Commit at LF. Restart the fractional second, including any pending tick.
    T1CONbits.TMR1ON = 0;
    TMR1H = 0x80;
    TMR1L = 0;
    PIR1bits.TMR1IF = 0;
    T1CONbits.TMR1ON = 1;
    rtc.hour = fields[HH];
    rtc.minute = fields[MI];
    rtc.second = fields[SS];
    ++revision;
    ack_pending = 1;
}

static void timer_tick(void)
{
    TMR1H = 0x80;
    TMR1L = 0;
    PIR1bits.TMR1IF = 0;
    if (!crystal_ready) {
        crystal_ready = 1;       // First 1024 cycles are for stabilization.
        return;
    }
    if (rx_pos && ++rx_age >= 2u) rx_pos = 0;  // Discard stale partial frames.
    ++revision;
    if (++rtc.second < 60u) return;
    rtc.second = 0;
    if (++rtc.minute < 60u) return;
    rtc.minute = 0;
    if (++rtc.hour >= 24u) {
        rtc.hour = 0;
        midnight();
    }
}

void __interrupt() clock_isr(void)
{
    // One RX byte per pass so that Timer1 always has priority.
    if (PIR1bits.TMR1IF) timer_tick();
    if (PIR1bits.RCIF) {
        if (RC1STAbits.OERR) {
            RC1STAbits.CREN = 0;
            RC1STAbits.CREN = 1;
            rx_pos = 0;
            return;
        }
        uint8_t bad = RC1STAbits.FERR;  // Read FERR before removing the byte
        uint8_t c = RC1REG;
        if (bad) rx_pos = 0;
        else sync_byte(c);
    }
}

// Nonblocking replies, including the original host's single 'K' acknowledgment.
static void uart_service(void)
{
    static const char legacy_id[] = "Q18326\n";
    static const char date_id[] = "Q18325D\n";
    static uint8_t next;
    if (!PIR1bits.TXIF) return;
    if (ack_pending) {
        ack_pending = 0;
        TX1REG = 'K';
    } else if (identify && crystal_ready && !time_fault) {
        uint8_t c = identify == 2u ? date_id[next] : legacy_id[next];
        TX1REG = c;
        ++next;
        if (c == '\n') {
            next = 0;
            identify = 0;
        }
    }
}

// Also retry when a sync changes hours/minutes without changing seconds.
static clock_time snapshot(void)
{
    uint8_t v;
    clock_time t;
    do {
        v = revision;
        t.second = rtc.second;
        t.minute = rtc.minute;
        t.hour = rtc.hour;
        t.century = rtc.century;
        t.year = rtc.year;
        t.month = rtc.month;
        t.day = rtc.day;
    } while (v != revision);
    return t;
}

// TM1637, LSB first. The existing E40364 uses GRID3/SEG8 for the colon.
static uint8_t send_byte(uint8_t data)
{
    for (uint8_t i = 0; i < 8; i++) {
        DIO = data & 1u;
        WAIT();
        CLK = 1;
        WAIT();
        CLK = 0;
        WAIT();
        data >>= 1;
    }

    // Sample ACK on pulse nine.
    DIO = 1;
    WAIT();
    CLK = 1;
    WAIT();
    uint8_t ack = !PORTCbits.RC0;
    CLK = 0;
    WAIT();
    return ack;
}

// GRID1..4 = DS1 pins 12,9,8,6. GRID5 and GRID6 are unused.
static uint8_t buf[6];
static const uint8_t num[10] = {
    0x3F, 0x06, 0x5B, 0x4F, 0x66,
    0x6D, 0x7D, 0x07, 0x7F, 0x6F
};

static uint8_t send_frame(uint8_t cmd)
{
    uint8_t ok = PORTCbits.RC0 && PORTCbits.RC1;
    DIO = 0;
    WAIT();
    CLK = 0;
    WAIT();
    ok &= send_byte(cmd);
    if (cmd == 0xC0) {
        for (uint8_t i = 0; i < 6; i++) {
            ok &= send_byte(buf[i]);
        }
    }
    DIO = 0;
    WAIT();
    CLK = 1;
    WAIT();
    DIO = 1;
    WAIT();
    return ok;
}


static bool update_display(const uint8_t next[4], uint8_t level)
{
    static uint8_t sent_level = 0xFF;
    bool changed = (level != sent_level);
    for (uint8_t i=0; i<4; ++i) {
        if (buf[i] != next[i]) changed = true;
        buf[i] = next[i];
    }
    if (!changed) return true;
    uint8_t ok = send_frame(0x40);
    ok &= send_frame(0xC0);
    ok &= send_frame(level ? (uint8_t)(0x87u + level) : 0x80u);
    sent_level = ok ? level : 0xFF;    // Retry on missing ACK
    return ok != 0;
}

// Timer2 runs at 2 MHz. A broken or disconnected DHT11 cannot stop the RTC.
static uint8_t pulse(uint8_t level)
{
    TMR2=0;
    PIR1bits.TMR2IF=0;
    while (DATA == level) {
        if (PIR1bits.TMR2IF) return 255;
    }
    return TMR2;
}

static uint8_t temperature, humidity;
static uint8_t dht_read(void)
{
    uint8_t d[5]={0};
    if (!DATA) return DHT_NO_REPLY;
    RELEASE=0;
    __delay_ms(20);
    RELEASE=1;
    __delay_us(8);
    if (pulse(1)==255 || pulse(0)==255 || pulse(1)==255) return DHT_NO_REPLY;
    for (uint8_t i=0; i<5; ++i) {
        uint8_t v=0;
        for (uint8_t j=0; j<8; ++j) {
            if (pulse(0)==255) return DHT_TIMEOUT;
            uint8_t high=pulse(1);
            if (high==255) return DHT_TIMEOUT;
            v <<= 1;
            if (high>90) v |= 1; // 26-28 us (0) or about 70 us (1)
        }
        d[i]=v;
    }
    if ((uint8_t)(d[0]+d[1]+d[2]+d[3])!=d[4] ||
        d[0]>100 || d[2]>60 || !(d[0]|d[1]|d[2]|d[3])) return DHT_INVALID;
    temperature=d[2];
    humidity=d[0];
    return DHT_OK;
}

static uint16_t cds_read(void)
{
    __delay_us(50);
    ADCON0bits.GO_nDONE = 1;
    while (ADCON0bits.GO_nDONE) {}
    return ((uint16_t)ADRESH << 8) | ADRESL;
}

// +5V -- 10k -- RC3 -- CdS -- GND. Bright light gives a LOW ADC value.
static uint8_t cds_brightness(uint16_t adc, uint8_t previous)
{
    uint16_t light = 1023u - adc;
    uint8_t level = (uint8_t)(1u + light / 128u);
    if (previous == 0u) return level;
    if (level > previous && light < previous * 128u + 12u) return previous;
    if (level < previous && light + 12u >= (previous - 1u) * 128u) return previous;
    return level;
}

// Track ambient light independently of the switch-selected display mode.
// Only the display is blanked. Leave the oscillator, sensors and UART active.
static uint8_t cds_auto_level(uint16_t adc)
{
    static uint8_t previous, streak;
    static bool blank;

    if (blank) {
        if (adc > CDS_ON_ADC) {
            streak = 0;
            return 0;
        }
        if (++streak < CDS_ON_SAMPLES) return 0;
        streak = 0;
        blank = false;
        previous = 0;  // Select the new brightness without a stale level.
    } else if (adc >= CDS_OFF_ADC) {
        if (++streak >= CDS_OFF_SAMPLES) {
            blank = true;
            streak = 0;
            return 0;
        }
    } else {
        streak = 0;
    }

    previous = cds_brightness(adc, previous);
    return previous;
}

static bool sw_held;

static bool button_press(bool down)
{
    static uint8_t count;
    if (down == sw_held) count = 0;
    else if (++count >= 3u) {
        count = 0;
        sw_held = down;
        return down;
    }
    return false;
}

// A press on an auto-blanked display only wakes it. Subsequent presses
// advance the mode. Keep reading CdS independently of this temporary light.
static uint8_t display_control(enum display_mode *mode, uint8_t ambient,
                               bool sampled, bool down)
{
    static uint16_t remaining;  // CdS samples, about 100 ms each
    if (button_press(down)) {
        if (*mode == OFF_MODE)
            *mode = HOUR_MINUTE;
        else if (ambient || remaining)
            *mode = (enum display_mode)(*mode + 1);
    }
    if (*mode == OFF_MODE || ambient) {
        remaining = 0;
        return *mode == OFF_MODE ? 0u : ambient;
    }
    if (sw_held)
        remaining = DARK_WAKE_SECONDS * 10u;
    else if (sampled && remaining)
        --remaining;
    return remaining ? DARK_WAKE_LEVEL : 0u;
}

static void render(enum display_mode mode, clock_time t, uint8_t level,
                   uint8_t sensor_status, bool fault)
{
    uint8_t d[4] = {0};
    if (mode == OFF_MODE || level == 0u) {
        level = 0;
    } else if (mode == MONTH_DAY) {
        if (!t.month) {
            d[0] = d[1] = d[2] = d[3] = DASH;
        } else {
            d[0] = num[t.month / 10u];
            d[1] = num[t.month % 10u];
            d[2] = num[t.day / 10u];  // MMDD, colon off
            d[3] = num[t.day % 10u];
        }
    } else if (mode == HOUR_MINUTE || mode == MINUTE_SECOND) {
        if (fault) {
            d[0]=SEG_E; d[1]=SEG_R; d[2]=SEG_R; d[3]=num[5];
        } else {
            uint8_t left  = mode == HOUR_MINUTE ? t.hour : t.minute;
            uint8_t right = mode == HOUR_MINUTE ? t.minute : t.second;
            d[0] = num[left / 10u];
            d[1] = num[left % 10u];
            d[2] = num[right / 10u] | 0x80u;
            d[3] = num[right % 10u];
        }
    } else {
        d[3] = mode == TEMPERATURE ? SEG_C : SEG_H;
        if (sensor_status == DHT_WAIT) {
            d[1] = DASH; d[2] = DASH;
        } else if (sensor_status != DHT_OK) {
            d[1] = SEG_E; d[2] = num[sensor_status];
        } else {
            uint8_t v = mode == TEMPERATURE ? temperature : humidity;
            if (v >= 100u) d[0] = num[1];
            if (v >= 10u) d[1] = num[(v / 10u) % 10u];
            d[2] = num[v % 10u];
        }
    }
    (void)update_display(d, level);
}

static void board_init(void)
{
    TRISA = 0x3F;       // RA4, RA5 stay inputs for SOSC
    ANSELA = 0x33;
    WPUA = 0;
    LATAbits.LATA2 = 0;
    ANSELC = 0x08;      // RC3 / ANC3, pin 7
    LATC = 0x02;
    WPUC = 0x25;        // RC5 idle high, SW and DIO
    TRISC = 0x3D;       // RC1 output. UART TX enabled in uart_init().
    ADCON0 = 0;
    ADCON1 = 0;
    ADCON1bits.ADFM = 1;
    ADCON1bits.ADCS = 6; // Fosc/64
    ADCON0bits.CHS = 0x13;
    ADCON0bits.ADON = 1;
    PR2 = 255;
    T2CON = 0x05;       // Timer2: Fosc/4, 1:4, no interrupts
}

void main(void)
{
    enum display_mode mode = HOUR_MINUTE;
    uint8_t level = 0, cds_wait = 0, sensor_status = DHT_WAIT;
    uint8_t dht_wait = 200, last_second = 0;
    uint16_t quiet = 0;

    board_init();
    uart_init();
    timer1_init();
    __delay_ms(50);     // TM1637 power-up
    for (;;) {
        // Approximate loop delays are for UI and sensors only.
        bool sampled = (cds_wait == 0u);
        if (sampled) {
            level = cds_auto_level(cds_read());
            cds_wait = 10;
        }
        --cds_wait;
        uint8_t visible = display_control(&mode, level, sampled, SW_DOWN);
        if (dht_wait != 0u) --dht_wait;

        clock_time t = snapshot();
        if (t.second != last_second) {
            quiet = 0;
            last_second = t.second;
        } else if (quiet < 300u) ++quiet;
        bool fault = (quiet >= 300u);
        time_fault = (uint8_t)fault;
        uart_service();
        render(mode, t, visible, sensor_status, fault);

        // Leave at least ~62 ms before the next scheduled overflow when
        // starting the ~25 ms DHT exchange. Interrupts remain enabled.
        if (dht_wait == 0u && (fault || (crystal_ready && TMR1H < 0xF8u))) {
            sensor_status = dht_read();
            dht_wait = 250;
        }
        __delay_ms(10);
    }
}
