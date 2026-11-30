-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w41
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:37:35.573927+00:00
-- url     : https://prove2.me/submissions/0af09299-3d7e-402e-a0bb-da5b9c96f179

import Definitions.hex_a0.hex_94.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w41

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW41 = true := by decide +kernel
