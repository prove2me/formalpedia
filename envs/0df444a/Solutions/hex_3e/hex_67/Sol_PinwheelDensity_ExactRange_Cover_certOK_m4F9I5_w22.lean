-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I5_w22
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:41:24.334354+00:00
-- url     : https://prove2.me/submissions/a9a7c66a-7eb5-4c8c-abd1-951747005737

import Definitions.hex_55.hex_5a.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w22

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I5W22 = true := by decide +kernel
