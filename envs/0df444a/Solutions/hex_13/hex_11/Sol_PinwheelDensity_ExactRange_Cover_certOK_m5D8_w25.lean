-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w25
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:52:28.163903+00:00
-- url     : https://prove2.me/submissions/9e40b84d-fa7c-4411-803d-0f34bdd73951

import Definitions.hex_32.hex_04.Def_PinwheelDensity_ExactRange_Cert_m5D8_w25

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W25 = true := by decide +kernel
