-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w113
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:13:12.222939+00:00
-- url     : https://prove2.me/submissions/565a9a8b-064f-40ec-83da-c15baa2700b7

import Definitions.hex_f4.hex_8f.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w113

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW113 = true := by decide +kernel
