-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w125
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:50.714254+00:00
-- url     : https://prove2.me/submissions/e914be7b-c888-45b7-bae2-a6f12924bc55

import Definitions.hex_12.hex_71.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w125

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W125 = true := by decide +kernel
