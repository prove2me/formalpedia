-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w33
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:17:27.027289+00:00
-- url     : https://prove2.me/submissions/ee6e3048-bb47-4f33-87d7-472ca105d90d

import Definitions.hex_84.hex_88.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w33

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I9W33 = true := by decide +kernel
