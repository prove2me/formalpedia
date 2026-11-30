-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:29:03.10613+00:00
-- url     : https://prove2.me/submissions/b5d23fec-5d86-49f0-b6f2-1e8417e78236

import Definitions.hex_bf.hex_a5.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w6

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W6 = true := by decide +kernel
