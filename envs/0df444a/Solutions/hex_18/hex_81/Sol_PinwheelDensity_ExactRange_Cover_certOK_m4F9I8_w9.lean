-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:17:39.446064+00:00
-- url     : https://prove2.me/submissions/b20ac4c7-134c-41d8-9ad0-f1dc792f1c95

import Definitions.hex_cc.hex_2d.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w9

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W9 = true := by decide +kernel
