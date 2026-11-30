-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I7_w11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:21:06.600333+00:00
-- url     : https://prove2.me/submissions/1d53aec5-f055-4740-8f45-40e3732579db

import Definitions.hex_a7.hex_9c.Def_PinwheelDensity_ExactRange_Cert_m4F9I7_w11

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I7W11 = true := by decide +kernel
