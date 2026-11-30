-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w49
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:53:43.971014+00:00
-- url     : https://prove2.me/submissions/0e425a7e-891f-46ff-a4d9-2396427e5b21

import Definitions.hex_1b.hex_b2.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w49

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W49 = true := by decide +kernel
