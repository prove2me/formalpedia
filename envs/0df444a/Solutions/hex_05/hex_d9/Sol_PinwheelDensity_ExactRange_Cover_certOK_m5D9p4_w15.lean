-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w15
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:16:19.507213+00:00
-- url     : https://prove2.me/submissions/7cc1e802-5af6-430a-bb06-e9d3d85b5acd

import Definitions.hex_7d.hex_da.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w15

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W15 = true := by decide +kernel
