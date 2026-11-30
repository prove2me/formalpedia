-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I7_w25
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:21:13.269127+00:00
-- url     : https://prove2.me/submissions/f657c88e-1e49-4a0b-92ee-ba77378bafd8

import Definitions.hex_14.hex_e2.Def_PinwheelDensity_ExactRange_Cert_m4F9I7_w25

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I7W25 = true := by decide +kernel
