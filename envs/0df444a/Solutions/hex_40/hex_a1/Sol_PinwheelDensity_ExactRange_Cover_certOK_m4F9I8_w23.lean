-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w23
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:53:43.688829+00:00
-- url     : https://prove2.me/submissions/c7573781-d1b8-4691-8ce4-d46a272d84d1

import Definitions.hex_7d.hex_91.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w23

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W23 = true := by decide +kernel
