-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w145
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:05.399872+00:00
-- url     : https://prove2.me/submissions/7af80a82-5b1d-4c85-a61c-9e058c4d6051

import Definitions.hex_23.hex_7a.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w145

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W145 = true := by decide +kernel
