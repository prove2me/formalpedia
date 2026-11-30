-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I6_w21
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:04:01.877858+00:00
-- url     : https://prove2.me/submissions/033d43a4-e9a8-4cbb-b10a-c59656f6812a

import Definitions.hex_e1.hex_4b.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w21

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I6W21 = true := by decide +kernel
