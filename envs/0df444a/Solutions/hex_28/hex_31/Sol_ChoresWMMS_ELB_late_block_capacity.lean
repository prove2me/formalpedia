-- Prove2me | solution 1 for ChoresWMMS.ELB.late_block_capacity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:42:34.964891+00:00
-- url     : https://prove2.me/submissions/d6dff39f-9252-4144-b561-235397284e6e

import Theorems.hex_64.hex_6d.Thm_ChoresWMMS_e_lb_geometric_capacity
import Definitions.hex_7f.hex_01.Def_ChoresWMMS_ELowerBound

open ChoresWMMS ChoresWMMS.ELB

theorem solution (t : ℕ) (ht : 4 ≤ t) :
    (∀ (W : ℝ), 0 ≤ W → ∀ d : ℕ, t - 3 ≤ d → q t * W ≤ W * g t ^ d) ∧
    (∀ j : ℕ, t - 1 ≤ j → q t ≤ g t ^ (j - 2)) ∧
    q t ≤ (t : ℝ) / 3 := by
  have hg1 : 1 ≤ g t := by
    unfold g
    have : (0 : ℝ) ≤ 1 / (t : ℝ) := by positivity
    linarith
  have hmono : ∀ d : ℕ, t - 3 ≤ d → q t ≤ g t ^ d := fun d hd => pow_le_pow_right₀ hg1 hd
  refine ⟨?_, ?_, ?_⟩
  · intro W hW d hd
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hmono d hd) hW
  · intro j hj
    exact hmono (j - 2) (by omega)
  · have := e_lb_geometric_capacity t ht 0
    simp only [pow_zero, mul_one, CharP.cast_eq_zero, zero_add] at this
    show g t ^ (t - 3) ≤ (t : ℝ) / 3
    unfold g
    rw [le_div_iff₀ (by norm_num)]
    linarith
