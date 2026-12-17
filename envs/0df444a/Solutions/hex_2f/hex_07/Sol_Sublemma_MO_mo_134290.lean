-- Prove2me | solution 1 for Sublemma.MO.mo_134290
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T23:59:39.2942+00:00
-- url     : https://prove2.me/submissions/b64c02cd-3c72-4c6e-8a06-f8ef5d9fef76

import Mathlib

set_option autoImplicit false

theorem solution : ∀ a : ℝ, a = (9 - Real.sqrt 89) / 4 → ∀ p : ℝ → ℝ,
    (∀ x, p x = a * x ^ 3 + (1 / 2 - 6 * a) * x ^ 2 + (11 * a - 3 / 2) * x + 2 - 6 * a) →
    p 1 = 1 ∧ p 2 = 1 ∧ p 3 = p (3 - p 2) + p (3 - p 1) ∧
    deriv p 3 = deriv p (3 - p 2) * (1 - deriv p 2) + deriv p (3 - p 1) * (1 - deriv p 1) ∧
    ∀ x : ℝ, x ≤ 3 → 0 < p x := by
  intro a ha p hp
  have hs : Real.sqrt 89 ^ 2 = 89 := Real.sq_sqrt (by norm_num)
  have hq : 2 * a ^ 2 = 9 * a + 1 := by rw [ha]; nlinarith [hs]
  have hlo : -0.1086 < a ∧ a < -0.1084 := by
    have h0 : (9.4339 : ℝ) < Real.sqrt 89 := by
      apply Real.lt_sqrt_of_sq_lt; norm_num
    have h1 : Real.sqrt 89 < 9.4340 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [ha]; constructor <;> linarith
  have hd : ∀ x, deriv p x = 3 * a * x ^ 2 + (1 - 12 * a) * x + (11 * a - 3 / 2) := by
    intro x
    have hfun : p = fun x => a * x ^ 3 + (1 / 2 - 6 * a) * x ^ 2 + (11 * a - 3 / 2) * x + 2 - 6 * a :=
      funext hp
    have h := ((((hasDerivAt_pow 3 x).const_mul a).add ((hasDerivAt_pow 2 x).const_mul (1 / 2 - 6 * a))).add
      ((hasDerivAt_id x).const_mul (11 * a - 3 / 2))).add_const (2 - 6 * a)
    have h3 := h.congr_deriv (g' := 3 * a * x ^ 2 + (1 - 12 * a) * x + (11 * a - 3 / 2))
      (by push_cast; ring)
    have h4 : HasDerivAt p (3 * a * x ^ 2 + (1 - 12 * a) * x + (11 * a - 3 / 2)) x := by
      refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
      simp only [Pi.add_apply, id]
      rw [hp]; ring
    exact h4.deriv
  have p1 : p 1 = 1 := by rw [hp]; ring
  have p2 : p 2 = 1 := by rw [hp]; ring
  have p3 : p 3 = 2 := by rw [hp]; ring
  refine ⟨p1, p2, ?_, ?_, ?_⟩
  · rw [p1, p2, p3]; norm_num; rw [p2]; norm_num
  · rw [p1, p2]
    simp only [hd]
    norm_num
    linear_combination (-1 / 2 : ℝ) * hq
  · intro x hx
    rw [hp]
    obtain ⟨h1, h2⟩ := hlo
    nlinarith [sq_nonneg (x - 1), sq_nonneg (x - 2), sq_nonneg (x - 3), mul_nonneg (sub_nonneg.2 hx) (sq_nonneg (x - 1)),
      mul_nonneg (sub_nonneg.2 hx) (sq_nonneg (x - 2)), mul_nonneg (sub_nonneg.2 hx) (sq_nonneg (x + 1)), hq]
