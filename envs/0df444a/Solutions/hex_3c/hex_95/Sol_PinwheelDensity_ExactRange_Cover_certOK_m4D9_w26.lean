-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w26
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:08:55.900919+00:00
-- url     : https://prove2.me/submissions/75bf0e7c-9fbc-4311-8dd1-cc053362a661

import Definitions.hex_7c.hex_82.Def_PinwheelDensity_ExactRange_Cert_m4D9_w26

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D9W26 = true := by decide +kernel
