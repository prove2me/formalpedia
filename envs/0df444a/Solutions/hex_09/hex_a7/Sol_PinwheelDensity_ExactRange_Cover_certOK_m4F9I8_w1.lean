-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:06:14.877312+00:00
-- url     : https://prove2.me/submissions/8e76569a-afd3-4db7-93b6-dacfb491fee0

import Definitions.hex_e8.hex_59.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w1

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W1 = true := by decide +kernel
