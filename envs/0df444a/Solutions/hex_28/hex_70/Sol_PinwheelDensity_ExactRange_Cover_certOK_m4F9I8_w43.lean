-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w43
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:16:30.472203+00:00
-- url     : https://prove2.me/submissions/41e040c3-5f61-4743-be0b-037eead79876

import Definitions.hex_49.hex_e8.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w43

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W43 = true := by decide +kernel
