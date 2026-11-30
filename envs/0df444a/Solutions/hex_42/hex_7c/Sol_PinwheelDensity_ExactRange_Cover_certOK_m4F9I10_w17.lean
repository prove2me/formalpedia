-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I10_w17
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:42:42.13513+00:00
-- url     : https://prove2.me/submissions/20a725a6-168e-4c26-bcb4-6ea6ca98d39b

import Definitions.hex_6b.hex_b4.Def_PinwheelDensity_ExactRange_Cert_m4F9I10_w17

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I10W17 = true := by decide +kernel
