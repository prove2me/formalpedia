-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w28
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:35:24.857132+00:00
-- url     : https://prove2.me/submissions/ddf81654-74cc-4d01-8c40-5f74e46d1c7c

import Definitions.hex_d8.hex_60.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w28

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW28 = true := by decide +kernel
