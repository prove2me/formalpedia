-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w25
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:39:15.133423+00:00
-- url     : https://prove2.me/submissions/514f82e3-a798-4cad-b0a5-ae8f87c5b85e

import Definitions.hex_4e.hex_b6.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w25

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W25 = true := by decide +kernel
