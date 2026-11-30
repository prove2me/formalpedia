-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w32
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:56:17.928164+00:00
-- url     : https://prove2.me/submissions/7f2c498e-5ac6-4215-8f15-d6fc1dc5038c

import Definitions.hex_22.hex_e5.Def_PinwheelDensity_ExactRange_Cert_m4D8_w32

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D8W32 = true := by decide +kernel
