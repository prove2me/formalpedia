-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w17
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:47:51.382123+00:00
-- url     : https://prove2.me/submissions/0e985448-5459-4500-a49c-34cafad14995

import Definitions.hex_54.hex_1a.Def_PinwheelDensity_ExactRange_Cert_m5D8_w17

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W17 = true := by decide +kernel
