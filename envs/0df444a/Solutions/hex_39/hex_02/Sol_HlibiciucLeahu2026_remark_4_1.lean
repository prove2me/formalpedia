-- Prove2me | solution 1 for HlibiciucLeahu2026.remark_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T18:10:27.941414+00:00
-- url     : https://prove2.me/submissions/72a05fe0-1566-4bc6-aca9-e50a00e5abb1

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

theorem solution (R : ℝ → ℝ → ℝ) (t0 : ℝ) (hq : 0 < R t0 t0) :
    ((∃ A : ℝ → ℝ, ∀ x y, R x y = A x * A y) ↔
      ∀ x y, R t0 t0 * R x y = R x t0 * R y t0) ∧
    ∀ A : ℝ → ℝ, (∀ x y, R x y = A x * A y) →
      (∀ x, A x = R x t0 / Real.sqrt (R t0 t0)) ∨
      (∀ x, A x = -(R x t0 / Real.sqrt (R t0 t0))) := by
  let s := Real.sqrt (R t0 t0)
  have hs : 0 < s := Real.sqrt_pos.mpr hq
  have hsq : s^2 = R t0 t0 := Real.sq_sqrt hq.le
  constructor
  · constructor
    · rintro ⟨A,hA⟩ x y
      simp only [hA]
      ring
    · intro h
      refine ⟨fun x => R x t0 / s, fun x y => ?_⟩
      rw [div_mul_div_comm, ← pow_two, hsq, eq_div_iff hq.ne']
      simpa [mul_comm] using h x y
  · intro A hA
    have hh : (A t0)^2 = s^2 := by rw [hsq, hA, pow_two]
    have hsign : A t0 = s ∨ A t0 = -s := by
      have he : (A t0 - s) * (A t0 + s) = 0 := by nlinarith only [hh]
      rcases mul_eq_zero.mp he with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (by linarith only [h])
    rcases hsign with h | h
    · left
      intro x
      change A x = R x t0 / s
      rw [hA, h, mul_div_cancel_right₀ _ hs.ne']
    · right
      intro x
      change A x = -(R x t0 / s)
      rw [hA, h, mul_neg, neg_div, mul_div_cancel_right₀ _ hs.ne', neg_neg]
