-- Prove2me | solution 2 for C89cBilinearRefinement.thm_swapPair0_preserves_inF
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:30:37.71654+00:00
-- url     : https://prove2.me/submissions/314ab895-21b9-4688-81b2-4fcfca5f46a1

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem solution (ps : List (Bool × Bool)) (zm2 zm1 : Bool) :
    inF (swapPair0 ps) zm2 zm1 = inF ps zm2 zm1 := by
  cases ps with
  | nil => rfl
  | cons p rest =>
    rcases p with ⟨a0, b0⟩
    simp only [swapPair0, inF, allEqual, allDiff, n2Parity]
    cases a0 <;> cases b0 <;> rfl
