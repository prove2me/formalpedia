-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I6_w20
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:04:39.067961+00:00
-- url     : https://prove2.me/submissions/2a41b583-5367-4fc1-835e-f1b3569c8d95

import Definitions.hex_b3.hex_29.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w20

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I6W20 = true := by decide +kernel
