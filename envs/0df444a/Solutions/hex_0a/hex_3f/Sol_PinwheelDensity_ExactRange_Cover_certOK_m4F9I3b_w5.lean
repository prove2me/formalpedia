-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:30:24.439992+00:00
-- url     : https://prove2.me/submissions/6d63c51d-d5d3-4ff2-ad45-431861aa2467

import Definitions.hex_a1.hex_2e.Def_PinwheelDensity_ExactRange_Cert_m4F9I3b_w5

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I3bW5 = true := by decide +kernel
