-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:29:03.05925+00:00
-- url     : https://prove2.me/submissions/f028d3b7-7ac7-431f-bebc-32ddb3a7f937

import Definitions.hex_0a.hex_d6.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w4

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W4 = true := by decide +kernel
