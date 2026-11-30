-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w65
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:10:08.863208+00:00
-- url     : https://prove2.me/submissions/bd6be06f-ad3b-42f9-94a1-1384a79d0ee1

import Definitions.hex_55.hex_a6.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w65

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW65 = true := by decide +kernel
