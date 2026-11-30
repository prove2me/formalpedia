-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w125
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:42:47.649116+00:00
-- url     : https://prove2.me/submissions/774cc9e3-41c6-4785-b1c5-97da45973ffc

import Definitions.hex_30.hex_5e.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w125

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W125 = true := by decide +kernel
