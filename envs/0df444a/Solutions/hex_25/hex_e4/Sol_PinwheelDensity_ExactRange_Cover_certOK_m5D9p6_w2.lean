-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:21:41.134457+00:00
-- url     : https://prove2.me/submissions/43cbcdd5-be1e-4681-96bb-264e85def6fa

import Definitions.hex_55.hex_16.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w2

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W2 = true := by decide +kernel
