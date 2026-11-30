-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w86
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:03.716373+00:00
-- url     : https://prove2.me/submissions/6f06f34c-e0bf-413f-8d14-2719be89de6d

import Definitions.hex_f4.hex_6f.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w86

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W86 = true := by decide +kernel
