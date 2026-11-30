-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:29:27.996167+00:00
-- url     : https://prove2.me/submissions/64aee886-8f3f-4c99-b595-b7c6b293f290

import Definitions.hex_e3.hex_71.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w5

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W5 = true := by decide +kernel
