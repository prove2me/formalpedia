-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w45
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:12:14.015249+00:00
-- url     : https://prove2.me/submissions/af0b1c60-98dd-4a8a-9bb8-799831f04ae5

import Definitions.hex_7a.hex_c3.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w45

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W45 = true := by decide +kernel
