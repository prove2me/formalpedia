-- Prove2me | solution 1 for Casey2026.prop1
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-11T00:13:28.532522+00:00
-- url     : https://prove2.me/submissions/843a9a6e-6486-4dcc-b89e-486f736db327

import Definitions.hex_5b.hex_7d.Def_Casey2026_Defs
import Mathlib

set_option autoImplicit false

open Casey2026

theorem solution {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    (E : Election V C) (W : Finset C) (h : BPI E W) : TwoCorePlus E W := by
  classical
  -- Zero-payment witness: pay = 0, rem = 1 for every voter.
  let P : PaymentSystem V C := ⟨fun _ _ => 0, fun _ => 1⟩
  have hmax : ∀ (S : Finset C) (i : V), maxPay P S i ≤ 1 / ((sat E W i : ℚ) + 1) := by
    intro S i
    induction S using Finset.induction with
    | empty =>
      unfold maxPay
      simp only [Finset.fold_empty]
      positivity
    | insert a S ha ih =>
      unfold maxPay at ih ⊢
      rw [Finset.fold_insert ha]
      apply max_le _ ih
      show max 0 (P.pay i a) ≤ 1 / ((sat E W i : ℚ) + 1)
      apply max_le
      · positivity
      · show (0 : ℚ) ≤ 1 / ((sat E W i : ℚ) + 1)
        positivity
  refine ⟨P, ?_, ?_, ?_⟩
  · -- Supports
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i c; exact le_refl 0
    · intro i; exact zero_le_one
    · intro i; apply Finset.sum_eq_zero; intro c _; rfl
    · intro i; show (1 : ℚ) + ∑ c, P.pay i c = 1; simp [P]
    · intro c _; apply Finset.sum_eq_zero; intro i _; rfl
  · -- Capped: every sum is 0 ≤ quota
    intro c _
    have h0 : (∑ i ∈ approversIn E Finset.univ c, P.pay i c) = 0 := by
      apply Finset.sum_eq_zero; intro i _; rfl
    rw [h0]
    unfold quota
    apply div_nonneg <;> positivity
  · -- deviation power
    intro c hc
    have hBPI := h c hc
    refine lt_of_le_of_lt ?_ hBPI
    apply Finset.sum_le_sum
    intro i hi
    unfold devPot
    have hs : ((2 * sat E W i + 1 : ℕ) : ℚ) - (sat E W i : ℚ) = (sat E W i : ℚ) + 1 := by
      push_cast; ring
    rw [hs]
    have hmp := hmax W i
    have h1 : (1 : ℚ) / ((sat E W i : ℚ) + 1) ≤ 1 / ((sat E W i : ℚ) + 1) := le_rfl
    show max ((1 : ℚ) / ((sat E W i : ℚ) + 1)) (maxPay P W i) ≤ 1 / ((sat E W i : ℚ) + 1)
    exact max_le h1 hmp

