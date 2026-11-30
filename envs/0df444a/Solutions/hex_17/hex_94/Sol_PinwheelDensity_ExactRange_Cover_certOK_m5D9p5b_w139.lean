-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w139
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:27:02.336713+00:00
-- url     : https://prove2.me/submissions/9eb0e2e7-ed8d-4079-8529-da61a997d165

import Definitions.hex_e7.hex_9c.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w139

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW139 = true := by decide +kernel
