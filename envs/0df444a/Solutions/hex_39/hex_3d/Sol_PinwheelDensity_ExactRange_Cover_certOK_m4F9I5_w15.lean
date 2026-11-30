-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I5_w15
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:41:28.356776+00:00
-- url     : https://prove2.me/submissions/e66779f5-7a88-41eb-b0fe-410e803a766a

import Definitions.hex_59.hex_b0.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w15

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I5W15 = true := by decide +kernel
