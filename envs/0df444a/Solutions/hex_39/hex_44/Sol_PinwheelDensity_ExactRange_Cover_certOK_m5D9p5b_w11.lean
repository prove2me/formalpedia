-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:21:54.265064+00:00
-- url     : https://prove2.me/submissions/68aef36d-0981-441d-8aa7-9e07f220ccc5

import Definitions.hex_ed.hex_36.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w11

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW11 = true := by decide +kernel
