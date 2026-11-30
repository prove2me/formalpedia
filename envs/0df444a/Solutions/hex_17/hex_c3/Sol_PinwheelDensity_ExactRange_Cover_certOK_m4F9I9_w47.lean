-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w47
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:03:09.148993+00:00
-- url     : https://prove2.me/submissions/c344be24-624f-4fe2-a7c4-fce4474f5568

import Definitions.hex_d1.hex_f3.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w47

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I9W47 = true := by decide +kernel
