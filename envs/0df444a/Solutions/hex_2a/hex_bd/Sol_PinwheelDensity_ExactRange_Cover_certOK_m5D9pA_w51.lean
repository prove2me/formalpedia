-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9pA_w51
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:28:17.399048+00:00
-- url     : https://prove2.me/submissions/545fa4ec-be57-49de-bf93-f5990ef6986a

import Definitions.hex_5f.hex_94.Def_PinwheelDensity_ExactRange_Cert_m5D9pA_w51

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9pAW51 = true := by decide +kernel
