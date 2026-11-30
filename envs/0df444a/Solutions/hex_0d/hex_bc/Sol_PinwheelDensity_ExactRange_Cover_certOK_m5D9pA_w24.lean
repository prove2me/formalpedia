-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9pA_w24
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:13:10.700703+00:00
-- url     : https://prove2.me/submissions/a29aef03-3f68-4c02-9abb-436b478fb726

import Definitions.hex_f0.hex_e7.Def_PinwheelDensity_ExactRange_Cert_m5D9pA_w24

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9pAW24 = true := by decide +kernel
