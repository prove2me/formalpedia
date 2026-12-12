-- Prove2me | solution 2 for C89cBilinearRefinement.thm_swapPair0_preserves_Q_ell
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:30:26.436952+00:00
-- url     : https://prove2.me/submissions/14907923-ce5e-4046-9c8f-0065ba347ec2

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem solution (ps : List (Bool × Bool)) (zm2 zm1 : Bool) :
    Q_ell (swapPair0 ps) zm2 zm1 = Q_ell ps zm2 zm1 := by
  cases ps with
  | nil => rfl
  | cons p rest =>
    rcases p with ⟨a0, b0⟩
    simp only [swapPair0, Q_ell, n2Parity]
    cases a0 <;> cases b0 <;> rfl
