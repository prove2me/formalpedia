-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I4_w32
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:08:37.021911+00:00
-- url     : https://prove2.me/submissions/8347e449-688f-4f2d-8986-8473f1106b0c

import Definitions.hex_26.hex_e4.Def_PinwheelDensity_ExactRange_Cert_m4F9I4_w32

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I4W32 = true := by decide +kernel
