-- Prove2me | solution 2 for C89cBilinearRefinement.thm_swapPair0_swaps_ell2_ell2p
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:30:54.307108+00:00
-- url     : https://prove2.me/submissions/7b1ba36a-5d33-4172-86b6-1c3eebc17a07

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem solution (ps : List (Bool × Bool)) (zm2 zm1 : Bool) :
    ell2 (swapPair0 ps) zm2 zm1 = ell2p ps zm2 zm1 ∧
    ell2p (swapPair0 ps) zm2 zm1 = ell2 ps zm2 zm1 := by
  cases ps with
  | nil => simp [swapPair0, ell2, ell2p, xorFirsts]
  | cons p rest =>
    rcases p with ⟨a0, b0⟩
    simp [swapPair0, ell2, ell2p, xorFirsts]
