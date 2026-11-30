-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w87
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:13:12.741631+00:00
-- url     : https://prove2.me/submissions/b79efa5e-8db4-4118-a4b7-e889b80c629a

import Definitions.hex_39.hex_0d.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w87

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW87 = true := by decide +kernel
