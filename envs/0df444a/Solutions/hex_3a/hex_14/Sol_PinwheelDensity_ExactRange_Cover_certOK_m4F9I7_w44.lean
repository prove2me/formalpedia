-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I7_w44
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:21:06.65651+00:00
-- url     : https://prove2.me/submissions/6cf490b7-251f-45e8-8820-688a81c60730

import Definitions.hex_49.hex_92.Def_PinwheelDensity_ExactRange_Cert_m4F9I7_w44

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I7W44 = true := by decide +kernel
