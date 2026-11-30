-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w146
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:47.973842+00:00
-- url     : https://prove2.me/submissions/383504d3-ba8b-49d6-b588-0748272bcb9c

import Definitions.hex_d4.hex_48.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w146

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W146 = true := by decide +kernel
