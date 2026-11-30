-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w15
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:50:10.515885+00:00
-- url     : https://prove2.me/submissions/3089ba15-c7b5-49e8-bbaa-18299d62d0fa

import Definitions.hex_d2.hex_7f.Def_PinwheelDensity_ExactRange_Cert_m4F9I3b_w15

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I3bW15 = true := by decide +kernel
