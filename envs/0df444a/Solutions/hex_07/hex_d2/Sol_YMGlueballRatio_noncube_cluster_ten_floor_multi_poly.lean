-- Prove2me | solution 1 for YMGlueballRatio.noncube_cluster_ten_floor_multi_poly
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:23:16.724546+00:00
-- url     : https://prove2.me/submissions/47ea912d-2553-423b-8dbf-95f654341444

import Definitions.hex_59.hex_c4.Def_GlueballRatioCerts_8YMAN6

open YMGlueballRatio

theorem solution (a b : Nat) (ha : a >= 6) (hb : b >= 6) :
    a + b >= 10 := by omega
