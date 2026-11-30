-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I4_w18
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:10:27.766936+00:00
-- url     : https://prove2.me/submissions/3c990d5a-03ee-4517-bdd0-47ed168c7652

import Definitions.hex_14.hex_95.Def_PinwheelDensity_ExactRange_Cert_m4F9I4_w18

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I4W18 = true := by decide +kernel
