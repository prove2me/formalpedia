-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w53
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:35:58.717485+00:00
-- url     : https://prove2.me/submissions/abfdaf86-cbb6-4d7c-bba5-79c570e4616d

import Definitions.hex_27.hex_3c.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w53

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I9W53 = true := by decide +kernel
