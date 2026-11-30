-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w142
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:44:33.836611+00:00
-- url     : https://prove2.me/submissions/41c2c581-4164-4639-88bb-3b4679b216d2

import Definitions.hex_51.hex_98.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w142

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W142 = true := by decide +kernel
