-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w25
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:58:13.451747+00:00
-- url     : https://prove2.me/submissions/ee51a19e-a0a6-4aee-a464-6625e99e1081

import Definitions.hex_10.hex_a3.Def_PinwheelDensity_ExactRange_Cert_m4D9_w25

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D9W25 = true := by decide +kernel
