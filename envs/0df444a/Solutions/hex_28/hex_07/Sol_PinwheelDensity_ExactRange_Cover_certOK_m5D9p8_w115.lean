-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w115
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:06.075857+00:00
-- url     : https://prove2.me/submissions/2b40835e-12e8-4e10-9631-11277dc46e08

import Definitions.hex_ce.hex_8c.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w115

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W115 = true := by decide +kernel
