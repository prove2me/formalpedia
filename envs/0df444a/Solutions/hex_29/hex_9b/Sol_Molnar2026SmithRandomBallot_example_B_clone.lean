-- Prove2me | solution 1 for Molnar2026SmithRandomBallot.example_B_clone
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T03:16:10.137522+00:00
-- url     : https://prove2.me/submissions/b7fd1b6c-afc4-41ea-9a4e-462dfca8ab46

import Definitions.hex_3a.hex_3f.Def_Molnar2026SmithRandomBallot_Defs
import Mathlib
open Molnar2026SmithRandomBallot

variable {α : Type*} [DecidableEq α]

theorem solution :
    let R : Profile (Fin 4) 3 := ![[0, 3, 1, 2], [1, 2, 0, 3], [2, 0, 3, 1]]
    IsSubordinateClone R 0 3 ∧ IsFullSmith R Finset.univ ∧
      IsFullSmith (restrict R {0, 1, 2}) {0, 1, 2} ∧
      (1 : ℚ) / (smith R Finset.univ).card = 1/4 := by
  intro R
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨[], [1, 2], rfl⟩
    · exact ⟨[1, 2], [], rfl⟩
    · exact ⟨[2], [1], rfl⟩
  · simp only [IsFullSmith]
    decide +kernel


