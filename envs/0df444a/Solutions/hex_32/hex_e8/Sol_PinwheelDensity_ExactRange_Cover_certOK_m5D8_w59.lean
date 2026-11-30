-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w59
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:51:20.676154+00:00
-- url     : https://prove2.me/submissions/0f507899-2d34-4538-b16b-1479c38af98f

import Definitions.hex_c6.hex_73.Def_PinwheelDensity_ExactRange_Cert_m5D8_w59

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W59 = true := by decide +kernel
