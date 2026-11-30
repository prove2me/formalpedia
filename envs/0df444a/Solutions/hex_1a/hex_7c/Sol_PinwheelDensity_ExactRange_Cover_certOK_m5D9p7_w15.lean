-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w15
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:44.717391+00:00
-- url     : https://prove2.me/submissions/84c02057-ea55-4516-9570-15fb5678f679

import Definitions.hex_2f.hex_37.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w15

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W15 = true := by decide +kernel
