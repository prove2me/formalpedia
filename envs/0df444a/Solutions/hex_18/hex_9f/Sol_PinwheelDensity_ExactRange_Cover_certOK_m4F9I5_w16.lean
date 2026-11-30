-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I5_w16
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:41:59.274006+00:00
-- url     : https://prove2.me/submissions/4fa4283e-862a-4b97-bca8-5953e5deb1ed

import Definitions.hex_39.hex_e2.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w16

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I5W16 = true := by decide +kernel
