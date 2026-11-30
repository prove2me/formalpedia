-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:50:14.043764+00:00
-- url     : https://prove2.me/submissions/dbf2ade2-717a-45c1-b299-4b6977e00ed0

import Definitions.hex_a1.hex_2e.Def_PinwheelDensity_ExactRange_Cert_m4F9I3b_w5

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I3bW5 = true := by decide +kernel
