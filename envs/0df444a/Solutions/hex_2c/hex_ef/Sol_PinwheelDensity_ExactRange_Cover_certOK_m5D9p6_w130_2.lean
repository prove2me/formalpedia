-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w130
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:50:09.756854+00:00
-- url     : https://prove2.me/submissions/1a8539f9-2654-4727-83e8-16daaf34088c

import Definitions.hex_6f.hex_13.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w130

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W130 = true := by decide +kernel
