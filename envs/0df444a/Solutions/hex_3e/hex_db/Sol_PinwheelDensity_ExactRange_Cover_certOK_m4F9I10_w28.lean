-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I10_w28
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:42:56.591129+00:00
-- url     : https://prove2.me/submissions/4a983fec-f63e-4b0c-8f8c-3544bd4934be

import Definitions.hex_49.hex_a9.Def_PinwheelDensity_ExactRange_Cert_m4F9I10_w28

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I10W28 = true := by decide +kernel
