-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w18
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:34:00.803788+00:00
-- url     : https://prove2.me/submissions/595f6af0-e228-4f16-9d4d-874328cfa3b8

import Definitions.hex_2b.hex_8a.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w18

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W18 = true := by decide +kernel
