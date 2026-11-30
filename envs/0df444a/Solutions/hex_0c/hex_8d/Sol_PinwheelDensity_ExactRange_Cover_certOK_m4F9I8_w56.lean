-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w56
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:47:39.325754+00:00
-- url     : https://prove2.me/submissions/20b8e970-1c2d-4116-a2ec-49aa1be87cff

import Definitions.hex_90.hex_1d.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w56

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W56 = true := by decide +kernel
