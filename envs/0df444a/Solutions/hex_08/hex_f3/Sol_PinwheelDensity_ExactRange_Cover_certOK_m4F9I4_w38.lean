-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I4_w38
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:08:16.654126+00:00
-- url     : https://prove2.me/submissions/9ad39a9d-69c7-4822-8855-cd5f2631b928

import Definitions.hex_66.hex_f7.Def_PinwheelDensity_ExactRange_Cert_m4F9I4_w38

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I4W38 = true := by decide +kernel
