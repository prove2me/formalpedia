-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w22
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:03:11.279868+00:00
-- url     : https://prove2.me/submissions/5238cc33-ba44-4a64-bfc1-78c5cb9720f9

import Definitions.hex_2e.hex_42.Def_PinwheelDensity_ExactRange_Cert_m4D9_w22

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D9W22 = true := by decide +kernel
