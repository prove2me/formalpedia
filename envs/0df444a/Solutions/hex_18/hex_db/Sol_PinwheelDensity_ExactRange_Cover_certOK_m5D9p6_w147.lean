-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w147
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:30:24.090123+00:00
-- url     : https://prove2.me/submissions/ef2777a9-1aed-4e13-b511-18f98e9af456

import Definitions.hex_5c.hex_be.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w147

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W147 = true := by decide +kernel
