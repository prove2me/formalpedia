-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w94
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:29:25.787205+00:00
-- url     : https://prove2.me/submissions/a3b18fa4-9042-401c-85d9-2283f04296c2

import Definitions.hex_8c.hex_4e.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w94

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W94 = true := by decide +kernel
