-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I6_w39
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:04:01.589284+00:00
-- url     : https://prove2.me/submissions/5fed11e4-813c-4398-9253-4d42708d9385

import Definitions.hex_2b.hex_07.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w39

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I6W39 = true := by decide +kernel
