-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I7_w41
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:21:04.069917+00:00
-- url     : https://prove2.me/submissions/28715ed6-428a-4e35-b277-509bbec8b617

import Definitions.hex_06.hex_98.Def_PinwheelDensity_ExactRange_Cert_m4F9I7_w41

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I7W41 = true := by decide +kernel
