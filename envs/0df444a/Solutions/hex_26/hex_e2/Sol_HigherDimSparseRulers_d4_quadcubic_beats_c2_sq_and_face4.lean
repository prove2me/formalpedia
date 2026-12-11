-- Prove2me | solution 1 for HigherDimSparseRulers.d4_quadcubic_beats_c2_sq_and_face4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:44:51.17539+00:00
-- url     : https://prove2.me/submissions/d7974fac-7ac5-4a82-8cbc-407b9d73c751

import Definitions.hex_ac.hex_59.Def_HigherDimSparseRulers_9NQRY9

set_option maxRecDepth 200000
set_option maxHeartbeats 800000
open HigherDimSparseRulers

theorem solution :
    (5457124 : Nat) * 1000000 < (2352354 : Nat) * 2352354 ∧
    (5457124 : Nat) ^ 2 < 32 * (1000000 : Nat) ^ 2 := by
  decide
