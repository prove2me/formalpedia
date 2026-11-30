-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I11_w16
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:41:50.961585+00:00
-- url     : https://prove2.me/submissions/3dd6c1ec-48e4-4b00-b22b-56d0ebba495f

import Definitions.hex_b8.hex_a5.Def_PinwheelDensity_ExactRange_Cert_m4F9I11_w16

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I11W16 = true := by decide +kernel
