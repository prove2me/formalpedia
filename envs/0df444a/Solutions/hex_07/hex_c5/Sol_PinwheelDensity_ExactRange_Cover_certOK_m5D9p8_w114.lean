-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w114
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:30:00.217314+00:00
-- url     : https://prove2.me/submissions/13c3f278-31cc-44be-a8a1-c84fbd451968

import Definitions.hex_3c.hex_32.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w114

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W114 = true := by decide +kernel
