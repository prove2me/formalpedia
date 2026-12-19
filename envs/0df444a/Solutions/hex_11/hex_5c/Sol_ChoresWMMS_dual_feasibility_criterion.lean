-- Prove2me | solution 1 for ChoresWMMS.dual_feasibility_criterion
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:45:47.465483+00:00
-- url     : https://prove2.me/submissions/2540e67c-a1c9-4f8f-9d4a-d6c4045fc1e5

import Theorems.hex_8c.hex_d9.Thm_ChoresWMMS_fractional_assignment_duality

open Finset ChoresWMMS

theorem solution {N M : Type} [Fintype N] [Nonempty N] [DecidableEq N] [Fintype M] [DecidableEq M]
    (w : N → ℝ) (c : N → M → ℝ) (ρ β : ℝ) (hc : ∀ i h, 0 ≤ c i h)
    (hel : ∀ h, ∃ i, c i h ≤ ρ * w i) :
    (∃ x : N → M → ℝ, (∀ i h, 0 ≤ x i h) ∧ (∀ i h, ρ * w i < c i h → x i h = 0) ∧
      (∀ h, ∑ i, x i h = 1) ∧ ∀ i, ∑ h, c i h * x i h ≤ β * w i) ↔
    (∀ lam : N → ℝ, (∀ i, 0 ≤ lam i) → ∀ p : M → ℝ, (∀ h, 0 ≤ p h) →
      (∀ i h, c i h ≤ ρ * w i → p h ≤ lam i * c i h) → ∑ h, p h ≤ β * ∑ i, lam i * w i) := by
  constructor
  · rintro ⟨x, hx0, hxe, hx1, hxl⟩ lam hlam p hp hph
    calc ∑ h, p h = ∑ h, p h * ∑ i, x i h := by
          apply sum_congr rfl; intro h _; rw [hx1 h, mul_one]
      _ = ∑ i, ∑ h, p h * x i h := by
          rw [sum_comm]; apply sum_congr rfl; intro h _; rw [mul_sum]
      _ ≤ ∑ i, ∑ h, lam i * (c i h * x i h) := by
          apply sum_le_sum; intro i _; apply sum_le_sum; intro h _
          by_cases he : c i h ≤ ρ * w i
          · have := hph i h he
            have := hx0 i h
            nlinarith
          · push Not at he
            rw [hxe i h he]; simp
      _ = ∑ i, lam i * ∑ h, c i h * x i h := by
          apply sum_congr rfl; intro i _; rw [mul_sum]
      _ ≤ ∑ i, lam i * (β * w i) := by
          apply sum_le_sum; intro i _; exact mul_le_mul_of_nonneg_left (hxl i) (hlam i)
      _ = β * ∑ i, lam i * w i := by
          rw [mul_sum]; apply sum_congr rfl; intro i _; ring
  · intro hdual
    obtain ⟨x, hx0, hxe, hx1, hxl⟩ := fractional_assignment_duality w c
      (fun i h => c i h ≤ ρ * w i) hel β hdual hc
    exact ⟨x, hx0, fun i h hlt => hxe i h (not_le.mpr hlt), hx1, hxl⟩
