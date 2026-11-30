-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w54
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:05:13.862006+00:00
-- url     : https://prove2.me/submissions/5f7c5d78-ecba-4d91-9ceb-53811f82ad61

import Definitions.hex_4a.hex_fc.Def_PinwheelDensity_ExactRange_Cert_m4D9_w54

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D9W54 = true := by decide +kernel
