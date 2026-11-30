-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w46
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:01:17.134223+00:00
-- url     : https://prove2.me/submissions/d45d04bf-42b8-4d60-a43b-7914a4d9d848

import Definitions.hex_ec.hex_41.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w46

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W46 = true := by decide +kernel
