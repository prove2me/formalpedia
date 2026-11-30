-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I7_w37
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:21:07.377278+00:00
-- url     : https://prove2.me/submissions/5400e3a0-22da-4c8a-9afd-1c9f2372d4b2

import Definitions.hex_6a.hex_58.Def_PinwheelDensity_ExactRange_Cert_m4F9I7_w37

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I7W37 = true := by decide +kernel
