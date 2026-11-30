-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9pA_w33
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:14:47.807989+00:00
-- url     : https://prove2.me/submissions/007c86a7-2c86-4b89-9839-45645471d9c6

import Definitions.hex_01.hex_10.Def_PinwheelDensity_ExactRange_Cert_m5D9pA_w33

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9pAW33 = true := by decide +kernel
