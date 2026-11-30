-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w52
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:35:58.704151+00:00
-- url     : https://prove2.me/submissions/837c73a3-82b1-450b-829f-b75763fc6519

import Definitions.hex_00.hex_9f.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w52

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I9W52 = true := by decide +kernel
