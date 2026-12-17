-- Prove2me | solution 1 for Sublemma.MO.mo_431996
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T23:57:37.844515+00:00
-- url     : https://prove2.me/submissions/06b214a1-fb1d-4d0e-8d39-5e98658af1d9

import Mathlib

set_option autoImplicit false

theorem OMA.term431996 (a b c s : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hab : a + b = 1)
    (hs0 : 0 < s) (hs1 : s < 1) :
    (c * a * c) ^ (1 + s) * b ≤ (c * b * c) ^ s * (c * a * c) := by
  have hA : 0 ≤ c * a * c := by positivity
  have hcc : 0 ≤ c * c := by positivity
  rw [Real.rpow_one_add' hA (by linarith)]
  have e1 : c * a * c = (c * c) * a := by ring
  have e2 : c * b * c = (c * c) * b := by ring
  have h1 : (c * a * c) ^ s = (c * c) ^ s * a ^ s := by rw [e1, Real.mul_rpow hcc ha]
  have h2 : (c * b * c) ^ s = (c * c) ^ s * b ^ s := by rw [e2, Real.mul_rpow hcc hb]
  have ha1 : a ≤ 1 := by linarith
  have hb1 : b ≤ 1 := by linarith
  have h3 : a ^ s ≤ 1 := Real.rpow_le_one ha ha1 hs0.le
  have h4 : b ≤ b ^ s := by
    have h := Real.rpow_le_rpow_of_exponent_ge' hb hb1 hs0.le hs1.le
    simpa using h
  have h5 : a ^ s * b ≤ b ^ s := by
    calc a ^ s * b ≤ 1 * b := mul_le_mul_of_nonneg_right h3 hb
      _ = b := one_mul b
      _ ≤ b ^ s := h4
  have hcs : 0 ≤ (c * c) ^ s := Real.rpow_nonneg hcc s
  rw [h1, h2]
  calc c * a * c * ((c * c) ^ s * a ^ s) * b = (c * a * c) * (c * c) ^ s * (a ^ s * b) := by ring
    _ ≤ (c * a * c) * (c * c) ^ s * b ^ s := mul_le_mul_of_nonneg_left h5 (mul_nonneg hA hcs)
    _ = (c * c) ^ s * b ^ s * (c * a * c) := by ring

theorem solution : ∀ (n : ℕ) (a b c : Fin n → ℝ) (s : ℝ),
    (∀ i, 0 ≤ a i) → (∀ i, 0 ≤ b i) → (∀ i, 0 ≤ c i) → (∀ i, a i + b i = 1) →
    0 < s → s < 1 →
    ∑ i, (c i * a i * c i) ^ (1 + s) * b i ≤
      ∑ i, (c i * b i * c i) ^ s * (c i * a i * c i) := by
  intro n a b c s ha hb hc hab hs0 hs1
  apply Finset.sum_le_sum
  intro i _
  exact OMA.term431996 (a i) (b i) (c i) s (ha i) (hb i) (hc i) (hab i) hs0 hs1
