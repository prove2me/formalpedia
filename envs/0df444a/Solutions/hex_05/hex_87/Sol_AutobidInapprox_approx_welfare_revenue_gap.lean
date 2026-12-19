-- Prove2me | solution 1 for AutobidInapprox.approx_welfare_revenue_gap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T12:00:39.828473+00:00
-- url     : https://prove2.me/submissions/6c0a1363-8367-4e8a-a09a-74740d6137ed

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (hNR : I.NoReserve) (β : ℝ) (m : N → ℝ) (x : N → S → ℝ)
    (heq : I.IsApproxEquilibrium β m x) :
    ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.highestOther m i j) else 0) - β * ∑ i, (if m i = I.M then 0 else ∑ j, x i j * I.highestOther m i j) ≤
      I.welfare x - I.revenue m x ∧
    I.welfare x - I.revenue m x ≤
      ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.highestOther m i j) else 0) + β * ∑ i, (if m i = I.M then 0 else ∑ j, x i j * I.highestOther m i j) := by
  have hros := heq.2.2.2.2.1
  have hpace := heq.2.2.2.2.2
  have heff : ∀ i j, I.effReserve i j = 0 := fun i j => by
    unfold Instance.effReserve; rw [hNR.1 j, hNR.2 i j]; simp
  have hho0 : ∀ i j, 0 ≤ I.highestOther m i j := fun i j =>
    (Finset.le_fold_max 0).2 (Or.inl le_rfl)
  have hrev : I.revenue m x = ∑ i, ∑ j, x i j * I.highestOther m i j := by
    unfold Instance.revenue
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold Instance.price; rw [heff, max_eq_right (hho0 i j)]
  rw [hrev]
  unfold Instance.welfare
  constructor
  · rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with hm
    · rw [mul_zero, sub_zero, ← Finset.sum_sub_distrib]
      exact le_of_eq (Finset.sum_congr rfl fun j _ => by ring)
    · have := hros i
      linarith
  · rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with hm
    · rw [mul_zero, add_zero, ← Finset.sum_sub_distrib]
      exact le_of_eq (Finset.sum_congr rfl fun j _ => by ring)
    · have := hpace i hm
      linarith
