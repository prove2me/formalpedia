-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w34
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:19:45.809388+00:00
-- url     : https://prove2.me/submissions/f5b1dc97-d238-48c1-8502-781db2a351d5

import Definitions.hex_33.hex_c1.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w34

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W34 = true := by decide +kernel
