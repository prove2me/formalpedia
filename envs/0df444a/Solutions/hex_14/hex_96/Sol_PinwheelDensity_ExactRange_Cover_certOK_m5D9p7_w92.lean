-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w92
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:47.900507+00:00
-- url     : https://prove2.me/submissions/5ea26780-b3a5-4bb8-88ab-47881ce00ede

import Definitions.hex_00.hex_77.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w92

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W92 = true := by decide +kernel
