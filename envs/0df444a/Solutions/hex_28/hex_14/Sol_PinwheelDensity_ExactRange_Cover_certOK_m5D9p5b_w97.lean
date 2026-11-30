-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w97
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:21:32.548203+00:00
-- url     : https://prove2.me/submissions/661934e4-9808-451a-8f64-8f1016206e30

import Definitions.hex_ef.hex_b2.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w97

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW97 = true := by decide +kernel
