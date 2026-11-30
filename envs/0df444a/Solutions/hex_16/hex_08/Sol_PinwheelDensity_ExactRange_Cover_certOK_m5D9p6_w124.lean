-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w124
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:00:56.95991+00:00
-- url     : https://prove2.me/submissions/07f568e1-acf5-4d72-bcb9-a6324c72aa4e

import Definitions.hex_c5.hex_38.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w124

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W124 = true := by decide +kernel
