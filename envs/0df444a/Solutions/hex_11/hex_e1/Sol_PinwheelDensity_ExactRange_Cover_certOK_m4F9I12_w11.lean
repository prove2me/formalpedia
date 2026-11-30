-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I12_w11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:01:31.265136+00:00
-- url     : https://prove2.me/submissions/23a8268f-1dd6-48b5-b1cd-b0d98a884771

import Definitions.hex_46.hex_16.Def_PinwheelDensity_ExactRange_Cert_m4F9I12_w11

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I12W11 = true := by decide +kernel
