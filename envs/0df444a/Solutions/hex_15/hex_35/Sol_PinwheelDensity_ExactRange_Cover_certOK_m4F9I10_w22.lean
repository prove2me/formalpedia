-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I10_w22
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:43:12.602742+00:00
-- url     : https://prove2.me/submissions/b4f08689-c6e9-4553-a9f2-b6444930e943

import Definitions.hex_56.hex_67.Def_PinwheelDensity_ExactRange_Cert_m4F9I10_w22

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I10W22 = true := by decide +kernel
