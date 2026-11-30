-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:25:48.757792+00:00
-- url     : https://prove2.me/submissions/5213c7fb-0f1e-4c85-a50e-55c8a6939d09

import Definitions.hex_dd.hex_b2.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w11

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W11 = true := by decide +kernel
