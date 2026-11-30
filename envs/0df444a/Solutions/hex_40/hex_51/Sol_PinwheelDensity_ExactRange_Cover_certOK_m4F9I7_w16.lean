-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I7_w16
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:21:09.223173+00:00
-- url     : https://prove2.me/submissions/70d2d0d9-74ad-4dcf-b5e5-612e8d93f46e

import Definitions.hex_8c.hex_ba.Def_PinwheelDensity_ExactRange_Cert_m4F9I7_w16

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I7W16 = true := by decide +kernel
