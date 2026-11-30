-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I4_w28
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:08:26.096955+00:00
-- url     : https://prove2.me/submissions/76c36f48-5385-4e8a-afc8-eca331915056

import Definitions.hex_c8.hex_1d.Def_PinwheelDensity_ExactRange_Cert_m4F9I4_w28

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I4W28 = true := by decide +kernel
