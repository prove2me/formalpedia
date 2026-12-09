-- Prove2me | solution 1 for GaussianSymplecticCore.pythagorean_quadrature_defect
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:35:14.156235+00:00
-- url     : https://prove2.me/submissions/d0e918be-8ac9-4cd7-bd5c-e50a1f73e441

import Definitions.hex_af.hex_17.Def_GaussianSymplecticCore_8G2ARP
import Theorems.hex_01.hex_8e.Thm_GaussianSymplecticCore_sq_nonneg

open GaussianSymplecticCore

theorem solution (a b c : Int) :
    let V : Mat2 := ⟨a, c, c, b⟩
    ((a + b) * (a + b) = 4 * matDet V + (a - b) * (a - b) + 4 * (c * c)) ∧
    (4 * matDet V ≤ (a + b) * (a + b)) ∧
    ((a ≠ b ∨ c ≠ 0) → 4 * matDet V < (a + b) * (a + b)) := by
  dsimp only [matDet]
  have hid : (a + b) * (a + b) = 4 * (a * b - c * c) + (a - b) * (a - b) + 4 * (c * c) := by
    have h1 : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]; omega
    have h2 : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]; omega
    rw [h1, h2, Int.mul_sub]; omega
  have hab_nn := sq_nonneg (a - b)
  have hc_nn := sq_nonneg c
  refine ⟨hid, by omega, ?_⟩
  intro hne
  have hpos_sq : ∀ z : Int, z ≠ 0 → 0 < z * z := by
    intro z hz
    by_cases hp : 0 < z
    · exact Int.mul_pos hp hp
    · have hn : 0 < -z := by omega
      have h := Int.mul_pos hn hn
      rw [Int.neg_mul_neg] at h; exact h
  cases hne with
  | inl hab =>
    have h1 := hpos_sq (a - b) (by omega)
    omega
  | inr hc =>
    have h1 := hpos_sq c hc
    omega
