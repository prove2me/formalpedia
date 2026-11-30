-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:30:24.476485+00:00
-- url     : https://prove2.me/submissions/d7ae1071-17f1-4038-8e84-6a341650578a

import Definitions.hex_c2.hex_74.Def_PinwheelDensity_ExactRange_Cert_m4F9I3b_w11

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I3bW11 = true := by decide +kernel
