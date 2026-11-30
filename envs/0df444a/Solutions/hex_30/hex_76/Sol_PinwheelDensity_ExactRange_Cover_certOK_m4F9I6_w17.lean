-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I6_w17
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:04:01.599173+00:00
-- url     : https://prove2.me/submissions/5ade9bcd-10da-4f4c-81ff-7b07a67a5ebf

import Definitions.hex_f4.hex_92.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w17

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I6W17 = true := by decide +kernel
