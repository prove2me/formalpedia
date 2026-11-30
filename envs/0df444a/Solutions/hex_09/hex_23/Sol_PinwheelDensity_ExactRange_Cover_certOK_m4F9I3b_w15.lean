-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w15
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:34:16.144445+00:00
-- url     : https://prove2.me/submissions/6ff8e291-5d39-4378-85d5-f0849299d867

import Definitions.hex_d2.hex_7f.Def_PinwheelDensity_ExactRange_Cert_m4F9I3b_w15

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I3bW15 = true := by decide +kernel
