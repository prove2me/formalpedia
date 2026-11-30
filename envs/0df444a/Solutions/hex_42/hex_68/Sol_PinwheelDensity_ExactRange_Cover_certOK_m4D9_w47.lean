-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w47
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:09:39.602107+00:00
-- url     : https://prove2.me/submissions/692a1653-c1e9-4463-9872-656db24837f0

import Definitions.hex_09.hex_4b.Def_PinwheelDensity_ExactRange_Cert_m4D9_w47

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D9W47 = true := by decide +kernel
