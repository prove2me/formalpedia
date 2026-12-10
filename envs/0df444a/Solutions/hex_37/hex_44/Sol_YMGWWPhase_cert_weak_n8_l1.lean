-- Prove2me | solution 1 for YMGWWPhase.cert_weak_n8_l1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:55:36.366054+00:00
-- url     : https://prove2.me/submissions/e4f4fe98-f79f-47bc-a0e4-2b9634ed6750

import Definitions.hex_f4.hex_81.Def_GWWPhaseCerts_8CMRGR

open YMGWWPhase

theorem solution : weakCertValid 899493 899494 903426 1349716 289012 287682 = true := by decide
