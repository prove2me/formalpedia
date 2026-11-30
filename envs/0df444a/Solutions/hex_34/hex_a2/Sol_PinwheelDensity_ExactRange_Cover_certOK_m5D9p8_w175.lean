-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w175
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:04.068836+00:00
-- url     : https://prove2.me/submissions/e7bed5c9-0163-4e78-8964-9d2057fc13a2

import Definitions.hex_d3.hex_cc.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w175

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W175 = true := by decide +kernel
