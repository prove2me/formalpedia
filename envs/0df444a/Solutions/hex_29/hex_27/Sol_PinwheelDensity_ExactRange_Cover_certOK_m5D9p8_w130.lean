-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w130
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:05.68196+00:00
-- url     : https://prove2.me/submissions/30f0b1f6-5e46-47d3-a558-ec6ee0536cff

import Definitions.hex_2a.hex_1b.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w130

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W130 = true := by decide +kernel
