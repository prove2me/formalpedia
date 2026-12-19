-- Prove2me | solution 1 for AutobidInapprox.approx_poa_multiplier_spread_capped_surplus
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T11:33:04.154481+00:00
-- url     : https://prove2.me/submissions/c04e5839-b264-4f26-8794-9c55488eaecf

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_41.hex_93.Thm_AutobidInapprox_approx_welfare_loss_le_revenue_spread

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hV : I.Valid) (hNR : I.NoReserve) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (m : N → ℝ) (x y : N → S → ℝ) (heq : I.IsApproxEquilibrium β m x) (hy : IsAllocation y)
    (κ : ℝ) (hκ : ∀ i i', m i ≤ κ * m i') :
    κ * I.welfare y +
      (κ - 1 + β) *
        ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.highestOther m i j) else 0) ≤
      (2 * κ - 1 + β) * I.welfare x +
        β * (κ - 1 + β) *
          ∑ i, (if m i = I.M then 0 else ∑ j, x i j * I.highestOther m i j) := by
  have hl := approx_welfare_loss_le_revenue_spread I hV hNR β hβ0 hβ1 m x y heq hy κ hκ
  have hros := heq.2.2.2.2.1
  have heff : ∀ i j, I.effReserve i j = 0 := fun i j => by
    unfold Instance.effReserve; rw [hNR.1 j, hNR.2 i j]; simp
  have hho0 : ∀ i j, 0 ≤ I.highestOther m i j := fun i j =>
    (Finset.le_fold_max 0).2 (Or.inl le_rfl)
  have hrev : I.revenue m x = ∑ i, ∑ j, x i j * I.highestOther m i j := by
    unfold Instance.revenue
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold Instance.price; rw [heff, max_eq_right (hho0 i j)]
  have hgap : ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.highestOther m i j) else 0) -
      β * ∑ i, (if m i = I.M then 0 else ∑ j, x i j * I.highestOther m i j) ≤
      I.welfare x - ∑ i, ∑ j, x i j * I.highestOther m i j := by
    unfold Instance.welfare
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with hm
    · rw [mul_zero, sub_zero, ← Finset.sum_sub_distrib]
      exact le_of_eq (Finset.sum_congr rfl fun j _ => by ring)
    · have := hros i
      linarith
  rw [hrev] at hl
  have hk : 0 ≤ κ - 1 + β := by
    have h1 := hκ (Classical.arbitrary N) (Classical.arbitrary N)
    have h2 := (heq.1 (Classical.arbitrary N)).1
    nlinarith
  have := mul_le_mul_of_nonneg_left hgap hk
  nlinarith
