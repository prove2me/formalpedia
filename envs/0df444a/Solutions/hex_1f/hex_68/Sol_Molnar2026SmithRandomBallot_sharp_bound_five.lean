-- Prove2me | solution 1 for Molnar2026SmithRandomBallot.sharp_bound_five
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T03:15:26.884185+00:00
-- url     : https://prove2.me/submissions/6500cb3a-833c-4053-bc7d-985335540131

import Definitions.hex_3a.hex_3f.Def_Molnar2026SmithRandomBallot_Defs
import Mathlib
open Molnar2026SmithRandomBallot

variable {α : Type*} [DecidableEq α]

theorem solution :
    let R : Profile (Fin 3) 5 := ![[0, 1, 2], [0, 1, 2], [1, 2, 0], [1, 2, 0], [2, 0, 1]]
    IsFullSmith R Finset.univ ∧ srb R Finset.univ 0 = 2/5 ∧ srb R Finset.univ 1 = 2/5 ∧
      ((5 : ℚ) - 1) / (2 * 5) = 2/5 := by
  intros
  try simp only [IsFullSmith, IsCondorcetWinner]
  decide +kernel


