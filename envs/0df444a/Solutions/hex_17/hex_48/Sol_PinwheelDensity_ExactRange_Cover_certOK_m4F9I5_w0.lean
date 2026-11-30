-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I5_w0
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:26:17.677879+00:00
-- url     : https://prove2.me/submissions/462b397a-d065-4022-adb1-0b08318428d7

import Definitions.hex_28.hex_90.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w0

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I5W0 = true := by decide +kernel
