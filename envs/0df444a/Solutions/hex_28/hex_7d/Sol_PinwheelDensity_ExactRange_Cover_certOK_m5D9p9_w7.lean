-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p9_w7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:24:07.578597+00:00
-- url     : https://prove2.me/submissions/6e704724-b8c3-4f10-91fa-db6485338fd0

import Definitions.hex_0a.hex_22.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w7

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p9W7 = true := by decide +kernel
