-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w34
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:35:58.692569+00:00
-- url     : https://prove2.me/submissions/f8493307-6148-40a5-8f96-90e8e1da00e6

import Definitions.hex_d1.hex_28.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w34

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I9W34 = true := by decide +kernel
