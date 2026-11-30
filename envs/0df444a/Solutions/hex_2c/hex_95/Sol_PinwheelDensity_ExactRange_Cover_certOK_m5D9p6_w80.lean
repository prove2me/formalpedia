-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w80
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:08:41.842409+00:00
-- url     : https://prove2.me/submissions/b56853b4-ef97-432c-adcf-250dbbd14c86

import Definitions.hex_9e.hex_a3.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w80

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W80 = true := by decide +kernel
