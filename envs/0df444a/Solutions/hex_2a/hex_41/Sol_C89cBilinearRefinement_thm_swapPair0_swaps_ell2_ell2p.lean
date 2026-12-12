-- Prove2me | solution 1 for C89cBilinearRefinement.thm_swapPair0_swaps_ell2_ell2p
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:25:25.355494+00:00
-- url     : https://prove2.me/submissions/90866aff-3063-4bc6-8f53-d052965c8c4f

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem solution (ps : List (Bool × Bool)) (zm2 zm1 : Bool) :
    ell2 (swapPair0 ps) zm2 zm1 = ell2p ps zm2 zm1 ∧
    ell2p (swapPair0 ps) zm2 zm1 = ell2 ps zm2 zm1 := by
  cases ps with
  | nil => simp [swapPair0, ell2, ell2p, xorFirsts]
  | cons p rest =>
    obtain ⟨a, b⟩ := p
    simp [swapPair0, ell2, ell2p, xorFirsts]
