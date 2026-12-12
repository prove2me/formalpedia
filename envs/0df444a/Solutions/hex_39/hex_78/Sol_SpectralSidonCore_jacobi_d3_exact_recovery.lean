-- Prove2me | solution 1 for SpectralSidonCore.jacobi_d3_exact_recovery
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:07:53.666213+00:00
-- url     : https://prove2.me/submissions/4ef80c78-779d-4a6b-b984-230ed38b516e

import Definitions.hex_7e.hex_15.Def_SpectralSidonCore_811SFS

open SpectralSidonCore

theorem solution
    (s1 s3 u1 u2 u1' u2' : Int)
    (hgap : s1 < s3)
    (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (hu1' : 0 ≤ u1') (hu2' : 0 ≤ u2')
    (he2 : u1 * u1 + u2 * u2 = u1' * u1' + u2' * u2')
    (he3 : s3 * (u1 * u1) + s1 * (u2 * u2) = s3 * (u1' * u1') + s1 * (u2' * u2')) :
    u1 = u1' ∧ u2 = u2' := by
  have hlin : (s3 - s1) * (u1 * u1 - u1' * u1') = 0 := by
    have hd : u2 * u2 - u2' * u2' = -(u1 * u1 - u1' * u1') := by omega
    have h1 : s3 * (u1 * u1 - u1' * u1') + s1 * (u2 * u2 - u2' * u2') = 0 := by
      simp only [Int.mul_sub]
      omega
    rw [hd] at h1
    simp only [Int.mul_neg, Int.sub_mul] at h1 ⊢
    omega
  have hw1 : u1 * u1 = u1' * u1' := by
    rcases Int.mul_eq_zero.mp hlin with h0 | h0
    · omega
    · omega
  have hw2 : u2 * u2 = u2' * u2' := by omega
  have eq_of_sq : ∀ (a b : Int), 0 ≤ a → 0 ≤ b → a * a = b * b → a = b := by
    intro a b ha hb hsq
    have hf : (a - b) * (a + b) = 0 := by
      simp only [Int.sub_mul, Int.mul_add]
      have hc : a * b = b * a := Int.mul_comm a b
      omega
    rcases Int.mul_eq_zero.mp hf with h | h <;> omega
  exact ⟨eq_of_sq u1 u1' hu1 hu1' hw1, eq_of_sq u2 u2' hu2 hu2' hw2⟩
