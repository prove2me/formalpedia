-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w113
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:49.421613+00:00
-- url     : https://prove2.me/submissions/2595c9ee-ce1e-4107-a1c3-342a5501b1b8

import Definitions.hex_58.hex_0f.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w113

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W113 = true := by decide +kernel
