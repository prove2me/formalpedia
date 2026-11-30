-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:54:00.535211+00:00
-- url     : https://prove2.me/submissions/f336e8b0-a865-4df5-8bb8-67995aac0cff

import Definitions.hex_10.hex_9e.Def_PinwheelDensity_ExactRange_Cert_m4D9_w8

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D9W8 = true := by decide +kernel
