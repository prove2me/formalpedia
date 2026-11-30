-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w47
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:50:06.703396+00:00
-- url     : https://prove2.me/submissions/495424ae-9872-45eb-b4e6-44656f26f030

import Definitions.hex_46.hex_aa.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w47

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W47 = true := by decide +kernel
