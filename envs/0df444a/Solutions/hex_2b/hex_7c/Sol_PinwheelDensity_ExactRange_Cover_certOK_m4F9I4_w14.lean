-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I4_w14
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:08:05.54648+00:00
-- url     : https://prove2.me/submissions/2db0e7d7-98c8-452f-9b2b-e82d478450a5

import Definitions.hex_de.hex_8d.Def_PinwheelDensity_ExactRange_Cert_m4F9I4_w14

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I4W14 = true := by decide +kernel
