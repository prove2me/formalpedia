-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w39
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:07.080152+00:00
-- url     : https://prove2.me/submissions/16e6629c-72f3-49e9-8249-cd5d718c8f1c

import Definitions.hex_4a.hex_b6.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w39

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W39 = true := by decide +kernel
