-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w211
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:29:38.573876+00:00
-- url     : https://prove2.me/submissions/1d6eac68-2b71-410a-837d-12e3596a2bc5

import Definitions.hex_27.hex_10.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w211

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W211 = true := by decide +kernel
