-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I5_w8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:41:20.685137+00:00
-- url     : https://prove2.me/submissions/7ed7c3e1-23de-48e6-a0e2-de757ecb02ea

import Definitions.hex_a4.hex_c2.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w8

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I5W8 = true := by decide +kernel
