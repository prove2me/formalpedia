-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w207
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:05.596472+00:00
-- url     : https://prove2.me/submissions/2f2ac180-7ee5-4253-b86f-36030b512ce1

import Definitions.hex_ac.hex_42.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w207

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W207 = true := by decide +kernel
