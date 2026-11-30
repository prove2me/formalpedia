-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w34
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:25:39.761896+00:00
-- url     : https://prove2.me/submissions/e09b3c4a-9fc3-4231-b57a-f689e63bce10

import Definitions.hex_d1.hex_28.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w34

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I9W34 = true := by decide +kernel
