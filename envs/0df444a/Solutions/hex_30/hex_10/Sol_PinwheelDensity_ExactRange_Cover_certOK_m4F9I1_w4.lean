-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I1_w4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:45:09.856398+00:00
-- url     : https://prove2.me/submissions/7437e154-3179-495f-9594-055efb5b4457

import Definitions.hex_10.hex_61.Def_PinwheelDensity_ExactRange_Cert_m4F9I1_w4

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I1W4 = true := by decide +kernel
