-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w56
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:03:06.840573+00:00
-- url     : https://prove2.me/submissions/279b84be-4801-4730-9792-9709f99a7ff9

import Definitions.hex_95.hex_f7.Def_PinwheelDensity_ExactRange_Cert_m5D8_w56

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W56 = true := by decide +kernel
