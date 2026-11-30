-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w30
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:49.982811+00:00
-- url     : https://prove2.me/submissions/38c5eef1-8b89-4ba4-8b14-137f34ce5c2f

import Definitions.hex_a1.hex_94.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w30

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W30 = true := by decide +kernel
