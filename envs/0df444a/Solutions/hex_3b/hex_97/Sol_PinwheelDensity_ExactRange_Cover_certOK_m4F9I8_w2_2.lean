-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:39:08.300881+00:00
-- url     : https://prove2.me/submissions/466f8bb5-46fa-43b3-9c20-664ced91073b

import Definitions.hex_48.hex_bf.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w2

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W2 = true := by decide +kernel
