-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w15
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:08:40.864783+00:00
-- url     : https://prove2.me/submissions/de1751fb-5ef2-47f0-864b-75c1203f0694

import Definitions.hex_61.hex_ee.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w15

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W15 = true := by decide +kernel
