-- Prove2me | solution 1 for AHU.Recurrence.theorem_2_1
-- status  : ACCEPTED   (prove)
-- author  : @Zehao Jin
-- created : 2026-12-08T19:08:39.8565+00:00
-- url     : https://prove2.me/submissions/bde4f4e3-9865-4371-ada1-7d72e1aee3de

import Mathlib

open Filter

namespace AHURecurrenceAux

lemma step {a b c : ℝ} (hc : 1 < c) (T : ℝ → ℝ)
    (hT : ∀ k : ℕ, T (c ^ (k + 1)) = a * T (c ^ (k + 1) / c) + b * c ^ (k + 1)) (k : ℕ) :
    T (c ^ (k + 1)) = a * T (c ^ k) + b * c ^ (k + 1) := by
  rw [hT k, pow_succ, mul_div_cancel_right₀ _ (by positivity : c ≠ 0)]

/-- Closed form: `(a - c) T(c^k) = b (a^{k+1} - c^{k+1})`. -/
lemma closed {a b c : ℝ} (hc : 1 < c) (T : ℝ → ℝ) (hT1 : T 1 = b)
    (hT : ∀ k : ℕ, T (c ^ (k + 1)) = a * T (c ^ (k + 1) / c) + b * c ^ (k + 1)) (k : ℕ) :
    (a - c) * T (c ^ k) = b * (a ^ (k + 1) - c ^ (k + 1)) := by
  induction k with
  | zero => simp [hT1]; ring
  | succ k ih =>
    rw [step hc T hT k]
    have : (a - c) * (a * T (c ^ k) + b * c ^ (k + 1))
        = a * ((a - c) * T (c ^ k)) + (a - c) * b * c ^ (k + 1) := by ring
    rw [this, ih]; ring

lemma closed_eq {b c : ℝ} (hc : 1 < c) (T : ℝ → ℝ) (hT1 : T 1 = b)
    (hT : ∀ k : ℕ, T (c ^ (k + 1)) = c * T (c ^ (k + 1) / c) + b * c ^ (k + 1)) (k : ℕ) :
    T (c ^ k) = b * c ^ k * (k + 1) := by
  induction k with
  | zero => simp [hT1]
  | succ k ih =>
    rw [step hc T hT k, ih]; push_cast; ring

end AHURecurrenceAux

open AHURecurrenceAux in
theorem solution {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 1 < c)
    (T : ℝ → ℝ) (hT1 : T 1 = b)
    (hT : ∀ k : ℕ, T (c ^ (k + 1)) = a * T (c ^ (k + 1) / c) + b * c ^ (k + 1)) :
    (a < c → ∃ C : ℝ, ∀ᶠ k : ℕ in atTop, T (c ^ k) ≤ C * c ^ k) ∧
    (a = c → ∃ C : ℝ, ∀ᶠ k : ℕ in atTop,
      T (c ^ k) ≤ C * (c ^ k * Real.logb 2 (c ^ k))) ∧
    (c < a → ∃ C : ℝ, ∀ᶠ k : ℕ in atTop,
      T (c ^ k) ≤ C * (c ^ k) ^ Real.logb c a) := by
  have hc0 : 0 < c := by linarith
  refine ⟨fun hac => ?_, fun hac => ?_, fun hca => ?_⟩
  · refine ⟨b * c / (c - a), Eventually.of_forall fun k => ?_⟩
    have h := closed hc T hT1 hT k
    have hca : 0 < c - a := by linarith
    have hak : 0 ≤ b * a ^ (k + 1) := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hca]
    have : T (c ^ k) * (c - a) = b * (c ^ (k + 1) - a ^ (k + 1)) := by linarith
    rw [this, pow_succ]
    nlinarith
  · rw [hac] at hT
    have hL : 0 < Real.logb 2 c := Real.logb_pos (by norm_num) hc
    refine ⟨2 * b / Real.logb 2 c, eventually_atTop.2 ⟨1, fun k hk => ?_⟩⟩
    rw [closed_eq hc T hT1 hT k, Real.logb_pow]
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hck : 0 < c ^ k := by positivity
    have : 2 * b / Real.logb 2 c * (c ^ k * (k * Real.logb 2 c)) = 2 * b * c ^ k * k := by
      field_simp
    rw [this]
    nlinarith [mul_nonneg hb hck.le]
  · refine ⟨b * a / (a - c), Eventually.of_forall fun k => ?_⟩
    have h := closed hc T hT1 hT k
    have hac : 0 < a - c := by linarith
    have ha0 : 0 < a := by linarith
    have hpow : (c ^ k) ^ Real.logb c a = a ^ k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le, mul_comm, Real.rpow_mul hc0.le,
        Real.rpow_logb hc0 hc.ne' ha0, Real.rpow_natCast]
    rw [hpow, div_mul_eq_mul_div, le_div_iff₀ hac, mul_comm, h, pow_succ]
    have : 0 ≤ b * c ^ (k + 1) := by positivity
    nlinarith
