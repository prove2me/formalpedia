-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I4_w47
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:08:35.562301+00:00
-- url     : https://prove2.me/submissions/382690bf-6e0b-42be-bf05-3c047043f7d6

import Definitions.hex_86.hex_b6.Def_PinwheelDensity_ExactRange_Cert_m4F9I4_w47

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I4W47 = true := by decide +kernel
