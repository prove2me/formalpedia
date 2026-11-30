-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I5_w10
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:41:44.218291+00:00
-- url     : https://prove2.me/submissions/e118de1d-07f8-41a4-b74e-15b7e1a02b36

import Definitions.hex_98.hex_62.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w10

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I5W10 = true := by decide +kernel
