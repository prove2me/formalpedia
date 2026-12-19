-- Prove2me | solution 1 for AutobidInapprox.cum_succ
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:27:07.628125+00:00
-- url     : https://prove2.me/submissions/4f5a48ba-cdb5-4c0b-9344-b31a191af5a6

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (i : N) :
    (∀ t, I.cumValue x i (t + 1) = I.cumValue x i t + ∑ j, x (t + 1) i j * I.val i j) ∧
    (∀ t, I.cumPayment m x i (t + 1) =
      I.cumPayment m x i t + ∑ j, x (t + 1) i j * I.highestOther (m (t + 1)) i j) ∧
    ((∀ t j, 0 ≤ x t i j) → (∀ j, 0 ≤ I.val i j) →
      Monotone (I.cumValue x i) ∧ Monotone (I.cumPayment m x i) ∧
      ∀ t, 0 ≤ I.cumValue x i t ∧ 0 ≤ I.cumPayment m x i t) := by
  have hV : ∀ t, I.cumValue x i (t + 1) = I.cumValue x i t + ∑ j, x (t + 1) i j * I.val i j :=
    fun t => by unfold Instance.cumValue; rw [Finset.sum_Icc_succ_top (by omega)]
  have hP : ∀ t, I.cumPayment m x i (t + 1) =
      I.cumPayment m x i t + ∑ j, x (t + 1) i j * I.highestOther (m (t + 1)) i j :=
    fun t => by unfold Instance.cumPayment; rw [Finset.sum_Icc_succ_top (by omega)]
  refine ⟨hV, hP, fun hx hv => ?_⟩
  have hho : ∀ t j, 0 ≤ I.highestOther (m t) i j := fun t j => by
    unfold Instance.highestOther; exact (Finset.le_fold_max 0).2 (Or.inl le_rfl)
  have mV : Monotone (I.cumValue x i) := monotone_nat_of_le_succ fun t => by
    rw [hV]; linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => mul_nonneg (hx (t+1) j) (hv j)]
  have mP : Monotone (I.cumPayment m x i) := monotone_nat_of_le_succ fun t => by
    rw [hP]
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => mul_nonneg (hx (t+1) j) (hho (t+1) j)]
  refine ⟨mV, mP, fun t => ⟨?_, ?_⟩⟩
  · have h0 : I.cumValue x i 0 = 0 := by unfold Instance.cumValue; simp
    rw [← h0]; exact mV (Nat.zero_le t)
  · have h0 : I.cumPayment m x i 0 = 0 := by unfold Instance.cumPayment; simp
    rw [← h0]; exact mP (Nat.zero_le t)
