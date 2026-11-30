-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w14
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:50:15.76415+00:00
-- url     : https://prove2.me/submissions/b4a74f9e-a69d-4ed9-b83c-2e06374a6900

import Definitions.hex_dd.hex_00.Def_PinwheelDensity_ExactRange_Cert_m4F9I3b_w14

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I3bW14 = true := by decide +kernel
