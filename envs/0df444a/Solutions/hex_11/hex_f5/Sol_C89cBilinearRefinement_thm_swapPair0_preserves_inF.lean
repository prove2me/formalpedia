-- Prove2me | solution 1 for C89cBilinearRefinement.thm_swapPair0_preserves_inF
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:25:51.690487+00:00
-- url     : https://prove2.me/submissions/618b2066-7ebd-448e-8b2f-34dab8621b06

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem solution (ps : List (Bool × Bool)) (zm2 zm1 : Bool) :
    inF (swapPair0 ps) zm2 zm1 = inF ps zm2 zm1 := by
  cases ps with
  | nil => rfl
  | cons p rest =>
    obtain ⟨a, b⟩ := p
    simp only [swapPair0, inF, allEqual, allDiff, n2Parity]
    cases a <;> cases b <;> simp
