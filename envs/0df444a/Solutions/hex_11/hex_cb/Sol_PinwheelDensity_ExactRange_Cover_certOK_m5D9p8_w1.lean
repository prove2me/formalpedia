-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:30:45.088702+00:00
-- url     : https://prove2.me/submissions/490ad87d-ebb0-4fb4-aac2-b495ee87fdc4

import Definitions.hex_49.hex_58.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w1

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W1 = true := by decide +kernel
