-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I2_w11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:02:04.340591+00:00
-- url     : https://prove2.me/submissions/bf682912-4859-4703-8bb4-213a979a4930

import Definitions.hex_ac.hex_e1.Def_PinwheelDensity_ExactRange_Cert_m4F9I2_w11

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I2W11 = true := by decide +kernel
