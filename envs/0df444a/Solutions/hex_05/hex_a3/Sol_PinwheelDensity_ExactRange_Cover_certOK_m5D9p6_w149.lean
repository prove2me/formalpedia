-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w149
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:50.109325+00:00
-- url     : https://prove2.me/submissions/3b4d1d78-80f9-45b4-9711-81c5c09c2c2d

import Definitions.hex_78.hex_59.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w149

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W149 = true := by decide +kernel
