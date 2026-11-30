-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I4_w50
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:08:26.18891+00:00
-- url     : https://prove2.me/submissions/97ad0784-e770-4a45-b34b-2ab37bc3892e

import Definitions.hex_a5.hex_ef.Def_PinwheelDensity_ExactRange_Cert_m4F9I4_w50

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I4W50 = true := by decide +kernel
