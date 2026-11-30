-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w124
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:04.517255+00:00
-- url     : https://prove2.me/submissions/0ae32ff2-85c9-4107-b1b3-45d5c16cd952

import Definitions.hex_ce.hex_22.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w124

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W124 = true := by decide +kernel
