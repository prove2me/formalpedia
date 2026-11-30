-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I5_w21
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:41:22.824003+00:00
-- url     : https://prove2.me/submissions/7aef1e31-38cc-4c99-bf4b-b9df627b7011

import Definitions.hex_3a.hex_38.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w21

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I5W21 = true := by decide +kernel
