-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w66
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:18:48.268607+00:00
-- url     : https://prove2.me/submissions/b16689b0-3c7c-4fe9-8a48-88814db74fa7

import Definitions.hex_c9.hex_a8.Def_PinwheelDensity_ExactRange_Cert_m5D8_w66

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W66 = true := by decide +kernel
