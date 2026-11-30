-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9pA_w19
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:25:12.320959+00:00
-- url     : https://prove2.me/submissions/14d853b0-a06f-4bad-9cd4-a22ce6054c82

import Definitions.hex_82.hex_aa.Def_PinwheelDensity_ExactRange_Cert_m5D9pA_w19

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9pAW19 = true := by decide +kernel
