-- Prove2me | solution 1 for Molnar2026SmithRandomBallot.example_B_uncovered
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T03:15:21.059884+00:00
-- url     : https://prove2.me/submissions/42a364cd-53ed-44fe-806c-270ae323c42f

import Definitions.hex_3a.hex_3f.Def_Molnar2026SmithRandomBallot_Defs
import Mathlib
open Molnar2026SmithRandomBallot

variable {α : Type*} [DecidableEq α]

theorem solution :
    let R : Profile (Fin 4) 3 := ![[0, 1, 2, 3], [1, 2, 3, 0], [3, 2, 0, 1]]
    (∀ x y : Fin 4, Beats R x y ↔
      (x, y) ∈ ({(0, 1), (1, 2), (1, 3), (2, 0), (2, 3), (3, 0)} : Finset (Fin 4 × Fin 4))) ∧
      (Beats R 2 3 ∧ ∀ z, Beats R 3 z → Beats R 2 z) ∧
      (∀ x y : Fin 4, y ≠ 3 → x ≠ y → ¬ (Beats R x y ∧ ∀ z, z ≠ x → Beats R y z → Beats R x z)) ∧
      Beats R 3 0 := by
  intros
  try simp only [IsFullSmith, IsCondorcetWinner]
  decide +kernel


