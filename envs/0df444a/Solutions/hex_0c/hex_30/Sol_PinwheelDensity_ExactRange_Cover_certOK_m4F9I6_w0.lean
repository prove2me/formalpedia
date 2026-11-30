-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I6_w0
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:03:46.770146+00:00
-- url     : https://prove2.me/submissions/af2445cc-bf4f-4805-9dc2-d273923d729e

import Definitions.hex_94.hex_bd.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w0

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I6W0 = true := by decide +kernel
