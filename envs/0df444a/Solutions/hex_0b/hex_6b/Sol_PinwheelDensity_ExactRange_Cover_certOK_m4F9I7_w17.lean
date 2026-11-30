-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I7_w17
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:21:03.308274+00:00
-- url     : https://prove2.me/submissions/fc6669bd-6eb7-468a-bbcc-4e95f5572828

import Definitions.hex_31.hex_e4.Def_PinwheelDensity_ExactRange_Cert_m4F9I7_w17

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I7W17 = true := by decide +kernel
