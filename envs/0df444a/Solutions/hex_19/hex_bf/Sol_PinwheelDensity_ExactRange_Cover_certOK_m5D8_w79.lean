-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w79
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:15:42.518138+00:00
-- url     : https://prove2.me/submissions/4552b1d6-90da-4d95-a052-4cfde39bbeaf

import Definitions.hex_e3.hex_54.Def_PinwheelDensity_ExactRange_Cert_m5D8_w79

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W79 = true := by decide +kernel
