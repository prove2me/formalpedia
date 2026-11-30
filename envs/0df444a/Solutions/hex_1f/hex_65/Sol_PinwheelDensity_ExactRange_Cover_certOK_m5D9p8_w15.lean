-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w15
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:29:14.208144+00:00
-- url     : https://prove2.me/submissions/941b8871-c024-41e4-9372-6e40d80c46ae

import Definitions.hex_aa.hex_51.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w15

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W15 = true := by decide +kernel
