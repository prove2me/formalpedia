-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w71
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:30:34.738379+00:00
-- url     : https://prove2.me/submissions/7caff90a-8c6e-4edb-89c1-08cb88cbe132

import Definitions.hex_30.hex_d6.Def_PinwheelDensity_ExactRange_Cert_m5D8_w71

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W71 = true := by decide +kernel
