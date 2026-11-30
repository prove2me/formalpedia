-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w32
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:44.408136+00:00
-- url     : https://prove2.me/submissions/7d7b3ed5-d62f-442c-8a6a-480e6e044175

import Definitions.hex_0d.hex_c0.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w32

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W32 = true := by decide +kernel
