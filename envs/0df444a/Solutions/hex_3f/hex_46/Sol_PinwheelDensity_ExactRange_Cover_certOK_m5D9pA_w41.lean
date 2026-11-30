-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9pA_w41
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:34:51.093713+00:00
-- url     : https://prove2.me/submissions/19a7f2af-158d-4ad6-ae4d-6f9e47604334

import Definitions.hex_ce.hex_7b.Def_PinwheelDensity_ExactRange_Cert_m5D9pA_w41

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9pAW41 = true := by decide +kernel
