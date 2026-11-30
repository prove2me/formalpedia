-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w130
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:38:55.964619+00:00
-- url     : https://prove2.me/submissions/040c484d-b568-4a6a-a81a-41bc246d4e8d

import Definitions.hex_6f.hex_13.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w130

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W130 = true := by decide +kernel
