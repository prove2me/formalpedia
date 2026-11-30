-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I11_w14
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:41:24.860868+00:00
-- url     : https://prove2.me/submissions/f4ea67e5-03dc-4ed1-bedd-eecaf4e6cfc2

import Definitions.hex_d2.hex_20.Def_PinwheelDensity_ExactRange_Cert_m4F9I11_w14

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I11W14 = true := by decide +kernel
