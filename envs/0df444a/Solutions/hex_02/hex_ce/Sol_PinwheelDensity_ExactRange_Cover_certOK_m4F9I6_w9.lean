-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I6_w9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:13:05.498504+00:00
-- url     : https://prove2.me/submissions/e25fba3a-9f24-4e27-a66f-76d0713999b8

import Definitions.hex_ea.hex_dd.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w9

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I6W9 = true := by decide +kernel
