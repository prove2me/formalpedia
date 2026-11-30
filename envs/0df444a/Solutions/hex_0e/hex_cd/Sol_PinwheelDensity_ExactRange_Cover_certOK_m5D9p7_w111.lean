-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w111
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:47.904516+00:00
-- url     : https://prove2.me/submissions/1f95c34d-b746-42da-a28b-87c7836293ad

import Definitions.hex_e5.hex_8a.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w111

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W111 = true := by decide +kernel
