-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I4_w16
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:08:15.25013+00:00
-- url     : https://prove2.me/submissions/1cac4cb8-0a1d-4526-a159-5b77d74e5651

import Definitions.hex_e2.hex_47.Def_PinwheelDensity_ExactRange_Cert_m4F9I4_w16

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I4W16 = true := by decide +kernel
