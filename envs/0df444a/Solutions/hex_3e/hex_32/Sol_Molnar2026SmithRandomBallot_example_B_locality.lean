-- Prove2me | solution 1 for Molnar2026SmithRandomBallot.example_B_locality
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T03:16:11.462839+00:00
-- url     : https://prove2.me/submissions/5551f05b-f7c3-4dd5-8923-17e53383c8d9

import Definitions.hex_3a.hex_3f.Def_Molnar2026SmithRandomBallot_Defs
import Mathlib
open Molnar2026SmithRandomBallot

variable {α : Type*} [DecidableEq α]

theorem solution :
    let R : Profile (Fin 5) 3 := ![[0, 1, 2, 3, 4], [2, 3, 4, 0, 1], [4, 0, 1, 2, 3]]
    let R' : Profile (Fin 5) 3 := ![[1, 0, 2, 3, 4], [2, 3, 4, 0, 1], [4, 0, 1, 2, 3]]
    let w : Fin 5 → ℚ := ![1, 2, 1, 1, 1]
    SwapOnOneBallot R R' 0 1 ∧
      (Beats R 0 1 ∧ Beats R 1 2 ∧ Beats R 2 3 ∧ Beats R 3 4 ∧ Beats R 4 0) ∧
      (Beats R' 0 1 ∧ Beats R' 1 2 ∧ Beats R' 2 3 ∧ Beats R' 3 4 ∧ Beats R' 4 0) ∧
      IsFullSmith R Finset.univ ∧ IsFullSmith R' Finset.univ ∧
      w 2 * topCount R Finset.univ 2 / (∑ y, w y * topCount R Finset.univ y) = 1/3 ∧
      w 2 * topCount R' Finset.univ 2 / (∑ y, w y * topCount R' Finset.univ y) = 1/4 := by
  intro R R' w
  refine ⟨⟨0, by decide +kernel, Or.inl ⟨[], [2, 3, 4], rfl, rfl⟩⟩, ?_⟩
  simp only [IsFullSmith]
  decide +kernel


