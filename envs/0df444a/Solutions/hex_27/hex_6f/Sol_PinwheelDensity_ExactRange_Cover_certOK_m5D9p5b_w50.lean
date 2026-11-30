-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w50
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:13:11.771468+00:00
-- url     : https://prove2.me/submissions/216f6129-fa84-4d9e-bfb0-58a5966bf117

import Definitions.hex_9c.hex_3d.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w50

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW50 = true := by decide +kernel
