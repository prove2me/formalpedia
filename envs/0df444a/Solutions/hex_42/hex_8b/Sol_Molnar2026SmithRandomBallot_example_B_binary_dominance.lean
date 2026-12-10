-- Prove2me | solution 1 for Molnar2026SmithRandomBallot.example_B_binary_dominance
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T03:15:23.975748+00:00
-- url     : https://prove2.me/submissions/5043a474-df69-4f11-a203-085c41be76d6

import Definitions.hex_3a.hex_3f.Def_Molnar2026SmithRandomBallot_Defs
import Mathlib
open Molnar2026SmithRandomBallot

variable {α : Type*} [DecidableEq α]

theorem solution :
    let R : Profile (Fin 4) 3 := ![[1, 0, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]
    IsCondorcetWinner R Finset.univ 0 ∧ Beats R 1 2 ∧ Beats R 2 3 ∧ Beats R 3 1 ∧
      randomBallot R Finset.univ 1 = 1/3 := by
  intros
  try simp only [IsFullSmith, IsCondorcetWinner]
  decide +kernel


