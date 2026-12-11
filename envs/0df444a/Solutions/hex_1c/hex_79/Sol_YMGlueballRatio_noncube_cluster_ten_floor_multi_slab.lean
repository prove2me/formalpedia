-- Prove2me | solution 1 for YMGlueballRatio.noncube_cluster_ten_floor_multi_slab
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:23:33.319319+00:00
-- url     : https://prove2.me/submissions/cd50739c-13d9-4990-abe0-8b9ba41e8a7b

import Definitions.hex_59.hex_c4.Def_GlueballRatioCerts_8YMAN6

open YMGlueballRatio

theorem solution (s1 s2 : Nat) (h1 : s1 >= 4) (h2 : s2 >= 4) :
    s1 + s2 + 2 >= 10 := by omega
