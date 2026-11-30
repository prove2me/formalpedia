-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w18
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:47:39.470079+00:00
-- url     : https://prove2.me/submissions/79137466-dc70-40e8-b2c8-940047a1a0f8

import Definitions.hex_f0.hex_99.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w18

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W18 = true := by decide +kernel
