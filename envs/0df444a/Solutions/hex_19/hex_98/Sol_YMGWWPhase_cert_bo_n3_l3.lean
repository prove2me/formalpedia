-- Prove2me | solution 1 for YMGWWPhase.cert_bo_n3_l3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:51:01.673428+00:00
-- url     : https://prove2.me/submissions/8470e47d-8acc-417a-9cd5-1e06033288ac

import Definitions.hex_f4.hex_81.Def_GWWPhaseCerts_8CMRGR

open YMGWWPhase

theorem solution : boCertValid 13992 14000 14001 14001 110326 = true := by decide
