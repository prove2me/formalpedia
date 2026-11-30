-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w73
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:31:43.97263+00:00
-- url     : https://prove2.me/submissions/1a0ce751-9df0-4c2b-9ba8-fc86b1c4ece4

import Definitions.hex_db.hex_0b.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w73

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W73 = true := by decide +kernel
