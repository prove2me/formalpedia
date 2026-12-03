-- Prove2me | solution 1 for MindUploadSampling.single_pulse_age_robust_identification_iff
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T09:06:48.431296+00:00
-- url     : https://prove2.me/submissions/11b7dfe2-0e11-4d36-a8cf-c419dae82654

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
theorem solution
    (D : Nat) (hD : 0 < D) (a b γ ε : ℝ)
    (ha : 0 < a) (hab : a ≤ b) (hγ : 0 < γ) (hγ1 : γ < 1) (hε : 0 ≤ ε) :
    (∀ j k : Nat, j < k → k ≤ D →
      ¬ ∃ y : ℝ,
        (a * γ ^ j - ε ≤ y ∧ y ≤ b * γ ^ j + ε) ∧
        (a * γ ^ k - ε ≤ y ∧ y ≤ b * γ ^ k + ε)) ↔
    2 * ε < (a - b * γ) * γ ^ (D - 1) := by
  have hγ0 : 0 ≤ γ := hγ.le
  have hγ1' : γ ≤ 1 := hγ1.le
  have hb : 0 < b := lt_of_lt_of_le ha hab
  constructor
  · intro h
    by_contra hcon
    push_neg at hcon
    obtain ⟨d, rfl⟩ : ∃ d, D = d + 1 := ⟨D - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hcon
    apply h d (d + 1) (by omega) le_rfl
    have hp : 0 ≤ γ ^ d := pow_nonneg hγ0 _
    have hd1 : γ ^ (d + 1) ≤ γ ^ d := pow_le_pow_of_le_one hγ0 hγ1' (by omega)
    refine ⟨a * γ ^ d - ε, ⟨le_rfl, ?_⟩, ⟨?_, ?_⟩⟩
    · have : a * γ ^ d ≤ b * γ ^ d := mul_le_mul_of_nonneg_right hab hp
      linarith
    · nlinarith
    · rw [pow_succ]; nlinarith
  · rintro h j k hjk hkD ⟨y, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
    have hpos : 0 < γ ^ (D - 1) := pow_pos hγ _
    have hab' : 0 < a - b * γ := by
      by_contra hc
      push_neg at hc
      nlinarith [mul_le_mul_of_nonneg_right hc hpos.le]
    have e1 : γ ^ (D - 1) ≤ γ ^ j := pow_le_pow_of_le_one hγ0 hγ1' (by omega)
    have e2 : γ ^ k ≤ γ ^ (j + 1) := pow_le_pow_of_le_one hγ0 hγ1' (by omega)
    have e3 : b * γ ^ k ≤ b * γ ^ (j + 1) := mul_le_mul_of_nonneg_left e2 hb.le
    have e4 : (a - b * γ) * γ ^ (D - 1) ≤ (a - b * γ) * γ ^ j := mul_le_mul_of_nonneg_left e1 hab'.le
    rw [pow_succ] at e3
    nlinarith
