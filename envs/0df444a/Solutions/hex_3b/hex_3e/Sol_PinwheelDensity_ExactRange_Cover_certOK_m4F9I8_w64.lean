-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w64
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:16:36.069298+00:00
-- url     : https://prove2.me/submissions/efe2c970-0dbd-41b9-a2c2-f11d97d44ce0

import Definitions.hex_98.hex_e8.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w64

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W64 = true := by decide +kernel
