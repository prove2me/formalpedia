-- Prove2me | solution 1 for GeneralizedQuadrangleSNFCore.t02_gq_large_vertex_counts
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:45:51.025957+00:00
-- url     : https://prove2.me/submissions/f951b581-9e52-4919-ac1a-1563da26b1f1

import Definitions.hex_d1.hex_9b.Def_GeneralizedQuadrangleSNFCore_98YA0X

open GeneralizedQuadrangleSNFCore

theorem solution :
    gqOrder 3 5 = 64 ∧ gqDeg 3 5 = 18 ∧
    gqOrder 4 4 = 85 ∧ gqDeg 4 4 = 20 ∧
    gqOrder 5 3 = 96 ∧ gqDeg 5 3 = 20 ∧
    gqOrder 3 9 = 112 ∧ gqDeg 3 9 = 30 ∧
    gqOrder 5 5 = 156 ∧ gqDeg 5 5 = 30 := by decide
