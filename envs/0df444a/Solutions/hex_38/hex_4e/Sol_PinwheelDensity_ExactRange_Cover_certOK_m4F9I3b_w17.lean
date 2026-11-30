-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w17
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:00:55.31296+00:00
-- url     : https://prove2.me/submissions/eb301d91-bcfc-427b-9a8e-c2cfa5299148

import Definitions.hex_d6.hex_22.Def_PinwheelDensity_ExactRange_Cert_m4F9I3b_w17

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I3bW17 = true := by decide +kernel
