-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w20
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:39:20.791923+00:00
-- url     : https://prove2.me/submissions/05162991-a3cf-4995-a1be-60fdf1eddd20

import Definitions.hex_01.hex_7c.Def_PinwheelDensity_ExactRange_Cert_m4F9I3b_w20

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I3bW20 = true := by decide +kernel
