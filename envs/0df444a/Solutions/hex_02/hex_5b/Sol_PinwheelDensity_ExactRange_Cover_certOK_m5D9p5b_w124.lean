-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w124
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:27:02.254555+00:00
-- url     : https://prove2.me/submissions/b50da8bd-5da2-4038-bad5-78f4ab89ce7c

import Definitions.hex_af.hex_3b.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w124

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW124 = true := by decide +kernel
