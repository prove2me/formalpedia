-- Prove2me | solution 1 for MindUpload.ThreeReadoutNoise.exactThreeIndependentReadoutCorrelations
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:05:31.146231+00:00
-- url     : https://prove2.me/submissions/9b289210-6de0-4ba2-ada7-e40e48006906

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

theorem solution
    (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (∃ x y z : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧ 0 ≤ z ∧ z ≤ 1 ∧
        x*y=a ∧ x*z=b ∧ y*z=c) ↔
      a*b ≤ c ∧ a*c ≤ b ∧ b*c ≤ a := by
  have ha' := ha.ne'
  have hb' := hb.ne'
  have hc' := hc.ne'
  constructor
  · rintro ⟨x, y, z, hx0, hx1, hy0, hy1, hz0, hz1, hxy, hxz, hyz⟩
    refine ⟨?_, ?_, ?_⟩
    · have e : a * b = x * x * c := by rw [← hxy, ← hxz, ← hyz]; ring
      rw [e]
      have : x * x ≤ 1 := by nlinarith
      nlinarith
    · have e : a * c = y * y * b := by rw [← hxy, ← hxz, ← hyz]; ring
      rw [e]
      have : y * y ≤ 1 := by nlinarith
      nlinarith
    · have e : b * c = z * z * a := by rw [← hxy, ← hxz, ← hyz]; ring
      rw [e]
      have : z * z ≤ 1 := by nlinarith
      nlinarith
  · rintro ⟨h1, h2, h3⟩
    have n1 : 0 ≤ a * b / c := div_nonneg (mul_nonneg ha.le hb.le) hc.le
    have n2 : 0 ≤ a * c / b := div_nonneg (mul_nonneg ha.le hc.le) hb.le
    have n3 : 0 ≤ b * c / a := div_nonneg (mul_nonneg hb.le hc.le) ha.le
    refine ⟨Real.sqrt (a * b / c), Real.sqrt (a * c / b), Real.sqrt (b * c / a),
      Real.sqrt_nonneg _, ?_, Real.sqrt_nonneg _, ?_, Real.sqrt_nonneg _, ?_, ?_, ?_, ?_⟩
    · calc Real.sqrt (a * b / c) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by rw [div_le_one hc]; exact h1)
        _ = 1 := Real.sqrt_one
    · calc Real.sqrt (a * c / b) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by rw [div_le_one hb]; exact h2)
        _ = 1 := Real.sqrt_one
    · calc Real.sqrt (b * c / a) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by rw [div_le_one ha]; exact h3)
        _ = 1 := Real.sqrt_one
    · rw [← Real.sqrt_mul n1]
      have e : a * b / c * (a * c / b) = a ^ 2 := by field_simp
      rw [e, Real.sqrt_sq ha.le]
    · rw [← Real.sqrt_mul n1]
      have e : a * b / c * (b * c / a) = b ^ 2 := by field_simp
      rw [e, Real.sqrt_sq hb.le]
    · rw [← Real.sqrt_mul n2]
      have e : a * c / b * (b * c / a) = c ^ 2 := by field_simp
      rw [e, Real.sqrt_sq hc.le]


