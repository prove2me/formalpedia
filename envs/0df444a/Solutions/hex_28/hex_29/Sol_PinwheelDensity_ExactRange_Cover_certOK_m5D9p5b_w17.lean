-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w17
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:30:09.805767+00:00
-- url     : https://prove2.me/submissions/f244cdb2-1dfc-414b-a874-3a907bb2f661

import Definitions.hex_b2.hex_7b.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w17

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW17 = true := by decide +kernel
