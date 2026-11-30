-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w47
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:25:48.294586+00:00
-- url     : https://prove2.me/submissions/87a1cc5e-171a-40ad-b110-a63947ef3dec

import Definitions.hex_ef.hex_79.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w47

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W47 = true := by decide +kernel
