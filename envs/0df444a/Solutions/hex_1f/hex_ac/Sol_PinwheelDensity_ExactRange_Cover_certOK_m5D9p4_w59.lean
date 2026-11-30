-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w59
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:17:55.09364+00:00
-- url     : https://prove2.me/submissions/bd31cf92-f193-4236-b1fb-be7348f70174

import Definitions.hex_d7.hex_b8.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w59

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W59 = true := by decide +kernel
