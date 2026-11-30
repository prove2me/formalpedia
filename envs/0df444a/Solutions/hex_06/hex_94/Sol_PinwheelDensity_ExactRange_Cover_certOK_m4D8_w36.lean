-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w36
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:56:10.600777+00:00
-- url     : https://prove2.me/submissions/2fb82945-5f2a-43e2-9a18-b19149da4ba2

import Definitions.hex_83.hex_c6.Def_PinwheelDensity_ExactRange_Cert_m4D8_w36

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D8W36 = true := by decide +kernel
