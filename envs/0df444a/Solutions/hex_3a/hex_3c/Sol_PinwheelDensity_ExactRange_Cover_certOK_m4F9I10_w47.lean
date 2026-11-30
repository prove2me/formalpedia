-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I10_w47
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:43:30.174494+00:00
-- url     : https://prove2.me/submissions/a2e1b271-5546-4b4e-a326-b11027a3061e

import Definitions.hex_81.hex_22.Def_PinwheelDensity_ExactRange_Cert_m4F9I10_w47

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I10W47 = true := by decide +kernel
