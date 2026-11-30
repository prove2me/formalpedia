-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w105
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:49.140166+00:00
-- url     : https://prove2.me/submissions/16a7019d-3ca6-4bca-b30d-67f16ef806fd

import Definitions.hex_29.hex_ba.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w105

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W105 = true := by decide +kernel
