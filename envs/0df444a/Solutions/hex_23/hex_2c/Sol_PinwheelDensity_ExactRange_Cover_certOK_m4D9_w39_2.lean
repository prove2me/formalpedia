-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w39
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:39:15.471522+00:00
-- url     : https://prove2.me/submissions/e074167b-607d-4db1-a5ff-715a71f1ad5b

import Definitions.hex_31.hex_45.Def_PinwheelDensity_ExactRange_Cert_m4D9_w39

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D9W39 = true := by decide +kernel
