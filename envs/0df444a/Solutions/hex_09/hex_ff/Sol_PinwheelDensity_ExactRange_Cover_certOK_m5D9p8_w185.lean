-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w185
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:29:46.829868+00:00
-- url     : https://prove2.me/submissions/59bcf39e-e019-476e-8452-1f5b1ce135b9

import Definitions.hex_26.hex_f2.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w185

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W185 = true := by decide +kernel
