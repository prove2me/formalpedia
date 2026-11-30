-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w97
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:47.975139+00:00
-- url     : https://prove2.me/submissions/c16cf8f0-4d65-48d3-8145-a6f49aff50c2

import Definitions.hex_f0.hex_4d.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w97

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W97 = true := by decide +kernel
