-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w69
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:06:12.556672+00:00
-- url     : https://prove2.me/submissions/dd35dcc2-c7a4-44ee-a040-9c8855605d9f

import Definitions.hex_f3.hex_c5.Def_PinwheelDensity_ExactRange_Cert_m5D8_w69

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W69 = true := by decide +kernel
