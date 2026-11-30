-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I11_w2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:40:49.371363+00:00
-- url     : https://prove2.me/submissions/3d6b13a8-1366-4883-b242-eb205bd01050

import Definitions.hex_e5.hex_6a.Def_PinwheelDensity_ExactRange_Cert_m4F9I11_w2

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I11W2 = true := by decide +kernel
