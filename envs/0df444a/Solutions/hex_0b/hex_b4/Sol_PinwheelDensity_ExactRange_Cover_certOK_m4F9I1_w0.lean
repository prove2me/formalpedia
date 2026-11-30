-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I1_w0
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:42:57.129104+00:00
-- url     : https://prove2.me/submissions/09675292-2169-4c55-be5d-7dad7bd06fbc

import Definitions.hex_15.hex_d8.Def_PinwheelDensity_ExactRange_Cert_m4F9I1_w0

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I1W0 = true := by decide +kernel
