-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w102
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:27:02.353226+00:00
-- url     : https://prove2.me/submissions/6ab5db47-8ed1-4464-8e82-092162532bb3

import Definitions.hex_95.hex_70.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w102

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW102 = true := by decide +kernel
