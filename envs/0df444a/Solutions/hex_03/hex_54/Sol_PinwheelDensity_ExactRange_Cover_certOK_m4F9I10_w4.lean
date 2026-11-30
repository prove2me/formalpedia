-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I10_w4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:42:27.399206+00:00
-- url     : https://prove2.me/submissions/2dfd6a14-ed6e-441d-b27c-386a9a6b76e4

import Definitions.hex_5e.hex_0e.Def_PinwheelDensity_ExactRange_Cert_m4F9I10_w4

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I10W4 = true := by decide +kernel
