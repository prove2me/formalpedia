-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w88
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:37:35.486901+00:00
-- url     : https://prove2.me/submissions/9c3b2c57-8c5f-4d38-a369-2310cb049c04

import Definitions.hex_79.hex_ce.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w88

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW88 = true := by decide +kernel
