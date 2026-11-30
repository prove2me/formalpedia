-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:56:05.604761+00:00
-- url     : https://prove2.me/submissions/6cf13175-c675-4337-84f2-36e84c88cf1b

import Definitions.hex_3d.hex_a4.Def_PinwheelDensity_ExactRange_Cert_m4D8_w4

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D8W4 = true := by decide +kernel
