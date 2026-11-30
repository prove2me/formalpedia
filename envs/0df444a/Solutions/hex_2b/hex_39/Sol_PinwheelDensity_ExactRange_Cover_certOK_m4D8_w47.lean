-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w47
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:56:12.783697+00:00
-- url     : https://prove2.me/submissions/dfce8349-8de7-4d50-9c2e-d07676dcdde8

import Definitions.hex_a1.hex_fe.Def_PinwheelDensity_ExactRange_Cert_m4D8_w47

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D8W47 = true := by decide +kernel
