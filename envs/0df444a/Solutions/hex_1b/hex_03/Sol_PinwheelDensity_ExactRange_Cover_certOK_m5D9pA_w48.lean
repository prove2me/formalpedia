-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9pA_w48
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:31:01.209479+00:00
-- url     : https://prove2.me/submissions/cdd4296a-0fbb-4c20-a7a5-f49a6a5acc66

import Definitions.hex_f0.hex_24.Def_PinwheelDensity_ExactRange_Cert_m5D9pA_w48

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9pAW48 = true := by decide +kernel
