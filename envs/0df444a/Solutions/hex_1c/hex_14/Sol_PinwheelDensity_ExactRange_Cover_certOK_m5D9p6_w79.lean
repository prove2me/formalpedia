-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w79
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:35.974063+00:00
-- url     : https://prove2.me/submissions/5cabe358-6cd8-47ca-8f6b-86b7f0b69e57

import Definitions.hex_ef.hex_1e.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w79

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W79 = true := by decide +kernel
