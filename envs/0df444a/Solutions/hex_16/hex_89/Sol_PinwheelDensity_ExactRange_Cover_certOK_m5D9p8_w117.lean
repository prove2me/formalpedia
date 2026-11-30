-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w117
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:05.078862+00:00
-- url     : https://prove2.me/submissions/72337567-c6ba-40e9-b257-fac6c09ee9f3

import Definitions.hex_6a.hex_91.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w117

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W117 = true := by decide +kernel
