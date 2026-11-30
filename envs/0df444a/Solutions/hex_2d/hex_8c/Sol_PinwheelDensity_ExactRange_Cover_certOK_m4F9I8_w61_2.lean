-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w61
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:54:01.560051+00:00
-- url     : https://prove2.me/submissions/abef2d7e-329b-49b0-9ada-d2d4766eeb45

import Definitions.hex_14.hex_b1.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w61

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W61 = true := by decide +kernel
