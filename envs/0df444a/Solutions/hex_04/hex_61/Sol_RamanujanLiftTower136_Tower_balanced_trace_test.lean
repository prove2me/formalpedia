-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.balanced_trace_test
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:59:25.674061+00:00
-- url     : https://prove2.me/submissions/6c9f14a5-91a1-49e7-af47-4f61f3024b54

import Mathlib

namespace RLT136TT

/-- Norm and trace of `a + bω` in the two real embeddings. -/
theorem norm_trace (a b : ℝ) :
    (a + b * ((1 + Real.sqrt 17) / 2)) * (a + b * ((1 - Real.sqrt 17) / 2)) = a ^ 2 + a * b - 4 * b ^ 2 ∧
    (a + b * ((1 + Real.sqrt 17) / 2)) + (a + b * ((1 - Real.sqrt 17) / 2)) = 2 * a + b := by
  have hs : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  constructor <;> nlinarith

/-- `x + x⁻¹ ≤ 2√17 ↔ ε₀⁻¹ ≤ x ≤ ε₀` for `x > 0`, where `ε₀ = 4 + √17`, `ε₀⁻¹ = √17 - 4`. -/
theorem trace_window (x : ℝ) (hx : 0 < x) :
    x + x⁻¹ ≤ 2 * Real.sqrt 17 ↔ Real.sqrt 17 - 4 ≤ x ∧ x ≤ 4 + Real.sqrt 17 := by
  have hs : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have key : x + x⁻¹ ≤ 2 * Real.sqrt 17 ↔ (x - (4 + Real.sqrt 17)) * (x - (Real.sqrt 17 - 4)) ≤ 0 := by
    have e : (x - (4 + Real.sqrt 17)) * (x - (Real.sqrt 17 - 4)) = x * (x + x⁻¹ - 2 * Real.sqrt 17) := by
      field_simp; nlinarith
    rw [e]
    constructor
    · intro h; exact mul_nonpos_of_nonneg_of_nonpos hx.le (by linarith)
    · intro h
      have := (mul_nonpos_iff.mp h)
      rcases this with ⟨_, h2⟩ | ⟨h1, _⟩
      · linarith
      · linarith
  rw [key]
  have h4 : Real.sqrt 17 - 4 < 4 + Real.sqrt 17 := by linarith
  constructor
  · intro h
    rcases mul_nonpos_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

/-- The trace test of (7.2): for `π₁ = √p·x`, `π₂ = √p/x` (`p > 0`, `x > 0`),
`(π₁ + π₂)² ≤ 68 p ↔ ε₀⁻¹ ≤ x ≤ ε₀`. -/
theorem trace_test (p x : ℝ) (hp : 0 < p) (hx : 0 < x) :
    (Real.sqrt p * x + Real.sqrt p * x⁻¹) ^ 2 ≤ 68 * p ↔
      Real.sqrt 17 - 4 ≤ x ∧ x ≤ 4 + Real.sqrt 17 := by
  rw [← trace_window x hx]
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp
  have hpp : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp.le
  have hs : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 17 := Real.sqrt_nonneg _
  have hy : 0 < x + x⁻¹ := by positivity
  have e : (Real.sqrt p * x + Real.sqrt p * x⁻¹) ^ 2 = p * (x + x⁻¹) ^ 2 := by
    calc (Real.sqrt p * x + Real.sqrt p * x⁻¹) ^ 2 = Real.sqrt p ^ 2 * (x + x⁻¹) ^ 2 := by ring
      _ = p * (x + x⁻¹) ^ 2 := by rw [hpp]
  rw [e, show (68 : ℝ) * p = p * (2 * Real.sqrt 17) ^ 2 by rw [mul_pow, hs]; ring]
  rw [mul_le_mul_iff_of_pos_left hp]
  exact pow_le_pow_iff_left₀ hy.le (by positivity) two_ne_zero

end RLT136TT

theorem solution :
    (∀ a b : ℝ,
      (a + b * ((1 + Real.sqrt 17) / 2)) * (a + b * ((1 - Real.sqrt 17) / 2)) = a ^ 2 + a * b - 4 * b ^ 2 ∧
      (a + b * ((1 + Real.sqrt 17) / 2)) + (a + b * ((1 - Real.sqrt 17) / 2)) = 2 * a + b) ∧
    (∀ x : ℝ, 0 < x →
      (x + x⁻¹ ≤ 2 * Real.sqrt 17 ↔ Real.sqrt 17 - 4 ≤ x ∧ x ≤ 4 + Real.sqrt 17)) ∧
    (∀ p x : ℝ, 0 < p → 0 < x →
      ((Real.sqrt p * x + Real.sqrt p * x⁻¹) ^ 2 ≤ 68 * p ↔
        Real.sqrt 17 - 4 ≤ x ∧ x ≤ 4 + Real.sqrt 17)) :=
  ⟨RLT136TT.norm_trace, RLT136TT.trace_window, fun p x hp hx => RLT136TT.trace_test p x hp hx⟩
