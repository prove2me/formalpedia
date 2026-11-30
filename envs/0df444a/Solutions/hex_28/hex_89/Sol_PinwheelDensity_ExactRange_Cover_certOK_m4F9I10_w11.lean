-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I10_w11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:42:53.722602+00:00
-- url     : https://prove2.me/submissions/42722f0e-d8e8-4fc8-8366-51b9f4069344

import Definitions.hex_71.hex_ff.Def_PinwheelDensity_ExactRange_Cert_m4F9I10_w11

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I10W11 = true := by decide +kernel
