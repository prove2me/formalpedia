-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I6_w22
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:04:01.992797+00:00
-- url     : https://prove2.me/submissions/d0445bed-09d2-492f-8f26-ef810c90beaa

import Definitions.hex_72.hex_4d.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w22

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I6W22 = true := by decide +kernel
