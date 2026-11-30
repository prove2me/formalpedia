-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w90
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:42:53.78927+00:00
-- url     : https://prove2.me/submissions/a31d910c-03a8-43c8-9e41-0bf05e5d0677

import Definitions.hex_05.hex_2d.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w90

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W90 = true := by decide +kernel
