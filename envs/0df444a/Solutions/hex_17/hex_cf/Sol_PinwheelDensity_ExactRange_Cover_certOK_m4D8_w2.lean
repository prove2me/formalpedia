-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:56:11.665659+00:00
-- url     : https://prove2.me/submissions/80c02dff-3ee2-49b0-ae0f-71266a09be50

import Definitions.hex_70.hex_cf.Def_PinwheelDensity_ExactRange_Cert_m4D8_w2

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D8W2 = true := by decide +kernel
