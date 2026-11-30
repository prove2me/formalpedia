-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:47:38.068176+00:00
-- url     : https://prove2.me/submissions/6b1aaa3f-c6e3-44a4-ae77-cad80c0a13c1

import Definitions.hex_b3.hex_18.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w6

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I9W6 = true := by decide +kernel
