-- Prove2me | solution 1 for C89cBilinearRefinement.thm_swapPair0_preserves_Q_ell
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:26:18.296267+00:00
-- url     : https://prove2.me/submissions/830c5612-356a-460b-8838-801f0e9f3c06

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem solution (ps : List (Bool × Bool)) (zm2 zm1 : Bool) :
    Q_ell (swapPair0 ps) zm2 zm1 = Q_ell ps zm2 zm1 := by
  cases ps with
  | nil => rfl
  | cons p rest =>
    obtain ⟨a, b⟩ := p
    simp only [swapPair0, Q_ell, n2Parity]
    cases a <;> cases b <;> simp
