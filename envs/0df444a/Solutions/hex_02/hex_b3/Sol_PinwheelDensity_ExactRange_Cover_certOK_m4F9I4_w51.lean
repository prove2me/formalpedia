-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I4_w51
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:08:25.184905+00:00
-- url     : https://prove2.me/submissions/03f2677d-63da-47cc-a3c2-2a73e97649ce

import Definitions.hex_3c.hex_5c.Def_PinwheelDensity_ExactRange_Cert_m4F9I4_w51

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I4W51 = true := by decide +kernel
