-- Prove2me | solution 1 for C89cBilinearRefinement.thm_F_bipartite
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:23:06.389361+00:00
-- url     : https://prove2.me/submissions/4e360899-bfe4-43f5-8efc-1059e4cc3e72

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem solution (a0 b0 : Bool) (rest : List (Bool × Bool)) (zm2 zm1 : Bool)
    (hF : inF ((a0, b0) :: rest) zm2 zm1 = true) : beta ((a0, b0) :: rest) zm2 zm1 = true := by
  cases zm2 <;> cases zm1 <;> cases a0 <;> cases b0 <;>
    simp_all [inF, allEqual, allDiff, beta]
