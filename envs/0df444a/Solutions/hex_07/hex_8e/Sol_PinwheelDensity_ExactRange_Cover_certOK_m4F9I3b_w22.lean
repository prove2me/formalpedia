-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w22
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:10:29.782497+00:00
-- url     : https://prove2.me/submissions/03082ef4-0070-44dc-bf7b-0c94cec356c2

import Definitions.hex_6d.hex_93.Def_PinwheelDensity_ExactRange_Cert_m4F9I3b_w22

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I3bW22 = true := by decide +kernel
