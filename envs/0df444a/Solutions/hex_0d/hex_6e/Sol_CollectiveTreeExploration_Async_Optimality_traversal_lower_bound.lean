-- Prove2me | solution 1 for CollectiveTreeExploration.Async.Optimality.traversal_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:36:30.827729+00:00
-- url     : https://prove2.me/submissions/9fa0b143-93fd-45c4-a7f4-0814619f7f76

import Mathlib
import Definitions.hex_da.hex_d6.Def_CollectiveTreeExploration_Async_LB_Traversal
import Definitions.hex_08.hex_c1.Def_CollectiveTreeExploration_Async_LB_BCR
import Theorems.hex_e2.hex_f4.Thm_CollectiveTreeExploration_Async_LB_BCR_hard_one
import Theorems.hex_fa.hex_eb.Thm_CollectiveTreeExploration_Async_LB_BCR_hard_succ
import Theorems.hex_e8.hex_7d.Thm_CollectiveTreeExploration_Async_LB_BCR_Gf_ge
import Theorems.hex_e4.hex_03.Thm_CollectiveTreeExploration_Async_LB_BCR_Cnext_ge
import Theorems.hex_d2.hex_9d.Thm_CollectiveTreeExploration_Async_LB_BCR_hard_competitive

namespace CollectiveTreeExploration.Async.LB.BCR

open scoped BigOperators

theorem exists_hard (w : ℕ) (hw : 1 ≤ w) :
    ∃ C : ℝ, ∃ D : ℕ, ∃ G : ℕ → Adv (List ℕ), Hard w C D G ∧ 1 ≤ C ∧ 1 ≤ D ∧
      γ ^ 2 * (w : ℝ) ^ 2 / 9 ≤ C := by
  induction w, hw using Nat.le_induction with
  | base =>
    refine ⟨1, 1, gen1, hard_one, le_refl _, le_refl _, ?_⟩
    simp [γ]; norm_num
  | succ w hw ih =>
    obtain ⟨C, D, G, hG, hC, hD, hb⟩ := ih
    refine ⟨Cnext C D, Dnext C D, _, hard_succ w C D G hG hw hC hD, ?_, ?_, ?_⟩
    · have := Cnext_ge C D hC hD
      have : 0 ≤ γ * Real.sqrt C := by
        unfold γ; positivity
      linarith
    · unfold Dnext; omega
    · have h1 := Cnext_ge C D hC hD
      have hγ : (0 : ℝ) < γ := by unfold γ; norm_num
      have hγ1 : γ ≤ 1 := by unfold γ; norm_num
      -- √C ≥ γ w / 3
      have hs : γ * w / 3 ≤ Real.sqrt C := by
        rw [show γ * (w : ℝ) / 3 = Real.sqrt ((γ * w / 3) ^ 2) by
          rw [Real.sqrt_sq]; positivity]
        apply Real.sqrt_le_sqrt
        nlinarith
      have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hs hγ.le]

end CollectiveTreeExploration.Async.LB.BCR

open CollectiveTreeExploration.Async in
theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∃ w₀ : ℕ, ∀ w : ℕ, w₀ ≤ w → ∀ z : LB.FracAlg, LB.FeasibleW w z →
      ∀ C : ℝ, LB.Competitive w C z → c * (w : ℝ) ^ 2 ≤ C := by
  refine ⟨LB.BCR.γ ^ 2 / 9, by unfold LB.BCR.γ; norm_num, 1, ?_⟩
  intro w hw z hz C hc
  obtain ⟨C', D, G, hG, -, hD, hb⟩ := LB.BCR.exists_hard w hw
  have := LB.BCR.hard_competitive w C' D G hG hD z hz C hc
  calc LB.BCR.γ ^ 2 / 9 * (w : ℝ) ^ 2 = LB.BCR.γ ^ 2 * (w : ℝ) ^ 2 / 9 := by ring
    _ ≤ C' := hb
    _ ≤ C := this

