-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.total_reflectXAt_fst
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:33:45.420866+00:00
-- url     : https://prove2.me/submissions/b3ef408f-780b-4b00-b8bb-4a8f46ded726

import Definitions.hex_4f.hex_f0.Def_SquareMaximality_ClosedWalk_Span
import Definitions.hex_5b.hex_4b.Def_SquareMaximality_ClosedWalk_PlaneReflection
import Theorems.hex_52.hex_c4.Thm_SquareMaximality_ClosedWalk_stepAt_reflectXAt_fst
import Theorems.hex_c1.hex_8b.Thm_SquareMaximality_ClosedWalk_position_fst_eq_sum

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
namespace SquareMaximality.ClosedWalk
theorem _root_.solution {n σ : ℕ} (ω : Word n) (hσ : σ ≤ n) :
    (total (reflectXAt σ ω)).1 = 2 * (position ω σ).1 - (total ω).1 := by
  have hsplit := Finset.sum_range_add_sum_Ico (fun j => (stepAt ω j).1) hσ
  calc
    (total (reflectXAt σ ω)).1 =
        ∑ j ∈ Finset.range n, (stepAt (reflectXAt σ ω) j).1 := by
      rw [← position_fst_eq_sum, position_length]
    _ = (∑ j ∈ Finset.range σ, (stepAt ω j).1) +
          ∑ j ∈ Finset.Ico σ n, -(stepAt ω j).1 := by
      rw [← Finset.sum_range_add_sum_Ico
        (fun j => (stepAt (reflectXAt σ ω) j).1) hσ]
      congr 1
      · apply Finset.sum_congr rfl
        intro j hj
        rw [stepAt_reflectXAt_fst, if_pos (Finset.mem_range.mp hj)]
      · apply Finset.sum_congr rfl
        intro j hj
        rw [stepAt_reflectXAt_fst, if_neg (Nat.not_lt_of_ge (Finset.mem_Ico.mp hj).1)]
    _ = 2 * (∑ j ∈ Finset.range σ, (stepAt ω j).1) -
        ((∑ j ∈ Finset.range σ, (stepAt ω j).1) +
          ∑ j ∈ Finset.Ico σ n, (stepAt ω j).1) := by
      rw [Finset.sum_neg_distrib]
      ring
    _ = 2 * (position ω σ).1 - (total ω).1 := by
      rw [position_fst_eq_sum, ← position_length, position_fst_eq_sum, ← hsplit]
end SquareMaximality.ClosedWalk
