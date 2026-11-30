-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9pA_w3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:35:29.773683+00:00
-- url     : https://prove2.me/submissions/dc8b3a9e-8814-413b-b254-80b20c09e239

import Definitions.hex_fa.hex_7d.Def_PinwheelDensity_ExactRange_Cert_m5D9pA_w3

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9pAW3 = true := by decide +kernel
