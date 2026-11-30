-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.class_number_arithmetic
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:15:23.323809+00:00
-- url     : https://prove2.me/submissions/baa17bec-37d0-475d-b87e-747b3a0a4aa3

import Mathlib

namespace RLT136NC

lemma s_sq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
lemma s_gt : 4 < Real.sqrt 17 := by
  rw [show (4 : ℝ) = Real.sqrt 16 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
lemma s_lt : Real.sqrt 17 < 4.2 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem minkowski : Real.sqrt 17 / 2 < 2.1 := by linarith [s_lt]

theorem eps_facts :
    (4 + Real.sqrt 17) * (4 - Real.sqrt 17) = -1 ∧
    (4 + Real.sqrt 17) + (4 + Real.sqrt 17)⁻¹ = 2 * Real.sqrt 17 ∧
    (4 + Real.sqrt 17) - (4 + Real.sqrt 17)⁻¹ = 8 ∧ (8 : ℝ) < 2 * Real.sqrt 17 := by
  have hinv : (4 + Real.sqrt 17)⁻¹ = Real.sqrt 17 - 4 := by
    apply inv_eq_of_mul_eq_one_right; nlinarith [s_sq]
  refine ⟨by nlinarith [s_sq], by rw [hinv]; ring, by rw [hinv]; ring, by linarith [s_gt]⟩

theorem prime_norms : ((5 + Real.sqrt 17) / 2) * ((5 - Real.sqrt 17) / 2) = 2 ∧
    (5 : ℤ) ^ 2 - 17 * 1 ^ 2 = 4 * 2 := by
  refine ⟨by nlinarith [s_sq], by norm_num⟩

theorem sign_patterns (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ c d : ℤ, ((c = 1 ∧ d = 0) ∨ (c = -1 ∧ d = 0) ∨ (c = 4 ∧ d = 1) ∨ (c = -4 ∧ d = -1)) ∧
      0 < x * (c + d * Real.sqrt 17) ∧ 0 < y * (c - d * Real.sqrt 17) := by
  have h1 := s_gt
  rcases lt_or_gt_of_ne hx with hx | hx <;> rcases lt_or_gt_of_ne hy with hy | hy
  · exact ⟨-1, 0, Or.inr (Or.inl ⟨rfl, rfl⟩), by push_cast; nlinarith, by push_cast; nlinarith⟩
  · exact ⟨-4, -1, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), by push_cast; nlinarith, by push_cast; nlinarith⟩
  · exact ⟨4, 1, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), by push_cast; nlinarith, by push_cast; nlinarith⟩
  · exact ⟨1, 0, Or.inl ⟨rfl, rfl⟩, by push_cast; nlinarith, by push_cast; nlinarith⟩

end RLT136NC

theorem solution :
    Real.sqrt 17 / 2 < 2.1 ∧
    ((5 + Real.sqrt 17) / 2) * ((5 - Real.sqrt 17) / 2) = 2 ∧
    ((4 + Real.sqrt 17) * (4 - Real.sqrt 17) = -1 ∧
      (4 + Real.sqrt 17) + (4 + Real.sqrt 17)⁻¹ = 2 * Real.sqrt 17 ∧
      (4 + Real.sqrt 17) - (4 + Real.sqrt 17)⁻¹ = 8 ∧ (8 : ℝ) < 2 * Real.sqrt 17) ∧
    (∀ x y : ℝ, x ≠ 0 → y ≠ 0 →
      ∃ c d : ℤ, ((c = 1 ∧ d = 0) ∨ (c = -1 ∧ d = 0) ∨ (c = 4 ∧ d = 1) ∨ (c = -4 ∧ d = -1)) ∧
        0 < x * (c + d * Real.sqrt 17) ∧ 0 < y * (c - d * Real.sqrt 17)) :=
  ⟨RLT136NC.minkowski, RLT136NC.prime_norms.1, RLT136NC.eps_facts, RLT136NC.sign_patterns⟩
