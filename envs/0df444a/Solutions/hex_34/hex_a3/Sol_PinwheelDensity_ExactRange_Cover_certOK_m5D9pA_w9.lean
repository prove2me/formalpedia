-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9pA_w9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:33:35.585146+00:00
-- url     : https://prove2.me/submissions/79412209-6870-4edf-8c12-522a2d3b584d

import Definitions.hex_d0.hex_c5.Def_PinwheelDensity_ExactRange_Cert_m5D9pA_w9

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9pAW9 = true := by decide +kernel
