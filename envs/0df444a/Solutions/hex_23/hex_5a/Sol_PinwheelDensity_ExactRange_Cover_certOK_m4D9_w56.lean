-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w56
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:39:13.311484+00:00
-- url     : https://prove2.me/submissions/90b5af2a-ed6b-4914-a92c-57013d7959e5

import Definitions.hex_13.hex_4f.Def_PinwheelDensity_ExactRange_Cert_m4D9_w56

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D9W56 = true := by decide +kernel
