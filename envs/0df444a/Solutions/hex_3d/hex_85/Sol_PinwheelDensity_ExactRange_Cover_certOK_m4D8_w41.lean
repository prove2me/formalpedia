-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w41
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:56:24.071008+00:00
-- url     : https://prove2.me/submissions/b1706f14-df10-4d2d-a855-4c7ff09cd28f

import Definitions.hex_da.hex_97.Def_PinwheelDensity_ExactRange_Cert_m4D8_w41

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D8W41 = true := by decide +kernel
