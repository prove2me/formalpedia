-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w122
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:49.390193+00:00
-- url     : https://prove2.me/submissions/d262b1fb-2d97-4421-90a2-5f38ed00d64a

import Definitions.hex_f7.hex_00.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w122

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W122 = true := by decide +kernel
