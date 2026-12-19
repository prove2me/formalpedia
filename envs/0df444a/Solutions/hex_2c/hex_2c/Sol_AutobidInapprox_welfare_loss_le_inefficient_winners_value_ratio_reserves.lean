-- Prove2me | solution 1 for AutobidInapprox.welfare_loss_le_inefficient_winners_value_ratio_reserves
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T14:00:04.036942+00:00
-- url     : https://prove2.me/submissions/c3545d76-9f83-4c49-a8c9-49233c168809

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_95.hex_1a.Thm_AutobidInapprox_welfare_loss_le_inefficient_revenue_value_ratio_reserves

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S]
    [Nonempty N] (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (m : N → ℝ) (x : N → S → ℝ)
    (heq : I.IsEquilibrium m x) (hfull : ∀ j, ∑ i, x i j = 1) (ρ : ℝ) (hρ1 : 1 ≤ ρ)
    (hρ : ∀ i i' j, 0 < I.val i j → I.val i' j ≤ ρ * I.val i j) :
    ρ * (I.optAllocWelfare - I.welfare x) ≤
      (ρ - 1) * ∑ i, (if ∃ j, 0 < x i j ∧
          I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        then ∑ j, x i j * I.val i j else 0) := by
  have h := welfare_loss_le_inefficient_revenue_value_ratio_reserves I hv m x heq hfull ρ hρ1 hρ
  obtain ⟨-, hx, -, -, hros, -⟩ := heq
  have hp0 : ∀ i j, 0 ≤ I.price m i j := fun i j =>
    le_trans ((Finset.le_fold_max _).2 (Or.inl le_rfl)) (le_max_right _ _)
  have hρ0 : 0 ≤ ρ - 1 := by linarith
  refine h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hρ0)
  split_ifs with hi
  · calc ∑ j, (if I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
          then x i j * I.price m i j else 0)
        ≤ ∑ j, x i j * I.price m i j := Finset.sum_le_sum fun j _ => by
          split_ifs
          · exact le_rfl
          · exact mul_nonneg (hx i j).1 (hp0 i j)
      _ ≤ ∑ j, x i j * I.val i j := hros i
  · refine le_of_eq (Finset.sum_eq_zero fun j _ => ?_)
    split_ifs with hlt
    · rcases (hx i j).1.lt_or_eq with hpos | h0
      · exact absurd ⟨j, hpos, hlt⟩ hi
      · rw [← h0, zero_mul]
    · rfl
