-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I2_w4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:32:14.116306+00:00
-- url     : https://prove2.me/submissions/f832a0f7-5a0b-4a12-9300-4e596cfe52ca

import Definitions.hex_cf.hex_eb.Def_PinwheelDensity_ExactRange_Cert_m4F9I2_w4

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I2W4 = true := by decide +kernel
