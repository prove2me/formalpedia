-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w52
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:54:00.965627+00:00
-- url     : https://prove2.me/submissions/36beb2f3-9b27-40ae-bfd5-1fc7b9b08ee9

import Definitions.hex_b2.hex_95.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w52

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W52 = true := by decide +kernel
