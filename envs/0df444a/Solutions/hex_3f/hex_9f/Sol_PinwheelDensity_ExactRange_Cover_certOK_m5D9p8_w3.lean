-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:25:38.816287+00:00
-- url     : https://prove2.me/submissions/eb6c7b41-7d55-4fab-b2a8-cccaddec45f9

import Definitions.hex_59.hex_12.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w3

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W3 = true := by decide +kernel
