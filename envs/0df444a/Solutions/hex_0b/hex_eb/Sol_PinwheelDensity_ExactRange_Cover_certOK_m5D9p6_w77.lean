-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w77
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:19:45.159433+00:00
-- url     : https://prove2.me/submissions/8f56090c-a4f7-4696-8473-ac5ffa7ee9a4

import Definitions.hex_83.hex_d3.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w77

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W77 = true := by decide +kernel
