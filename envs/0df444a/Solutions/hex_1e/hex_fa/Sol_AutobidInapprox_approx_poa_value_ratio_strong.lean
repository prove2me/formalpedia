-- Prove2me | solution 1 for AutobidInapprox.approx_poa_value_ratio_strong
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T13:26:34.810857+00:00
-- url     : https://prove2.me/submissions/b6fa1e03-4b7e-4d87-93e8-e359e3e8c1c1

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_dd.hex_e0.Thm_AutobidInapprox_approx_welfare_loss_le_inefficient_winners_value_ratio

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsApproxEquilibrium β m x) (ρ : ℝ)
    (hρ1 : 1 ≤ ρ) (hρ : ∀ i i' j, 0 < I.val i j → I.val i' j ≤ ρ * I.val i j) :
    (1 - β) * ρ * I.optAllocWelfare ≤ ((2 - β) * ρ - 1) * I.welfare x := by
  have hkey := approx_welfare_loss_le_inefficient_winners_value_ratio I hv β hβ0 hβ1 m x heq ρ hρ1 hρ
  have hle : ∑ i, (if ∃ j, 0 < x i j ∧
      I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
      then ∑ j, x i j * I.val i j else 0) ≤ I.welfare x := by
    unfold Instance.welfare
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs
    · exact le_rfl
    · exact Finset.sum_nonneg fun j _ => mul_nonneg (heq.2.1 i j).1 (hv i j)
  have hρ0 : 0 ≤ ρ - 1 := by linarith
  have h2 := mul_le_mul_of_nonneg_left hle hρ0
  nlinarith
