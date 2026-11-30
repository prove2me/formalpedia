-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w156
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:04.783208+00:00
-- url     : https://prove2.me/submissions/79d3fb55-ae8d-4ea9-af45-815a3062b119

import Definitions.hex_f4.hex_a2.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w156

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W156 = true := by decide +kernel
