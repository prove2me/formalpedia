-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w119
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:41:54.524967+00:00
-- url     : https://prove2.me/submissions/53d26ae7-749e-4961-a2ad-71f2a2c4f5c4

import Definitions.hex_d5.hex_03.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w119

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W119 = true := by decide +kernel
