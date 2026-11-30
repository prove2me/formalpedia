-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I4_w13
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:08:05.61912+00:00
-- url     : https://prove2.me/submissions/72b47b32-b1ec-459a-8736-c4d36906b399

import Definitions.hex_65.hex_b8.Def_PinwheelDensity_ExactRange_Cert_m4F9I4_w13

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I4W13 = true := by decide +kernel
