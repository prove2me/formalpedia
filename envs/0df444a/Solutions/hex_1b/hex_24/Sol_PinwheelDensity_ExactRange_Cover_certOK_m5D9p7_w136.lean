-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w136
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:43:00.359174+00:00
-- url     : https://prove2.me/submissions/c3f95635-7cae-4460-8969-050a8523c4d1

import Definitions.hex_93.hex_93.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w136

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W136 = true := by decide +kernel
