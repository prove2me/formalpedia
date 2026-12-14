-- Prove2me | solution 1 for Romaniv2026ClearRings.M2_polynomial_int_not_isClearRing
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:48:41.800555+00:00
-- url     : https://prove2.me/submissions/b2864363-4ec7-407e-b19a-bd4435437b35

import Definitions.hex_e2.hex_3d.Def_Romaniv2026ClearRings_Defs
import Mathlib

open Romaniv2026ClearRings Matrix Polynomial

namespace P2M_2a2b8517

/-- reduction `ℤ[X] → 𝔽₃`, `p ↦ p(0) mod 3`. -/
noncomputable def φ : ℤ[X] →+* ZMod 3 := (Int.castRingHom (ZMod 3)).comp Polynomial.constantCoeff

lemma φ_apply (p : ℤ[X]) : φ p = ((p.coeff 0 : ℤ) : ZMod 3) := by
  simp [φ, Polynomial.constantCoeff_apply]

lemma φ_X : φ (X : ℤ[X]) = 0 := by simp [φ_apply]

lemma φ_three : φ (3 : ℤ[X]) = 0 := by
  rw [map_ofNat]; decide

lemma unit_poly_int {p : ℤ[X]} (hp : IsUnit p) : p = 1 ∨ p = -1 := by
  rcases Polynomial.isUnit_iff.mp hp with ⟨r, hr, rfl⟩
  rcases Int.isUnit_iff.mp hr with rfl | rfl <;> simp

lemma key {c d : ℤ[X]} (h : X * c = 3 * d) : φ c = 0 ∧ φ d = 0 := by
  have h0 : (X * c).coeff 0 = (3 * d).coeff 0 := by rw [h]
  have h1 : (X * c).coeff 1 = (3 * d).coeff 1 := by rw [h]
  rw [Polynomial.coeff_X_mul_zero] at h0
  rw [Polynomial.coeff_X_mul] at h1
  have e3 : (3 : ℤ[X]) = C 3 := by simp
  rw [e3, Polynomial.coeff_C_mul] at h0 h1
  constructor
  · rw [φ_apply, h1]; push_cast
    have : (3 : ZMod 3) = 0 := by decide
    rw [this, zero_mul]
  · rw [φ_apply]
    have : d.coeff 0 = 0 := by omega
    rw [this]; simp

end P2M_2a2b8517

open P2M_2a2b8517 in
theorem solution : ¬ IsClearRing (Matrix (Fin 2) (Fin 2) (Polynomial ℤ)) := by
  intro h
  obtain ⟨r, u, ⟨v, hv, hrv⟩, hu, hA⟩ := h !![3, X; 0, 0]
  have hdet : r.det * v.det * r.det = r.det := by
    have := congrArg Matrix.det hrv
    simpa [Matrix.det_mul] using this
  have hu' : IsUnit u.det := (Matrix.isUnit_iff_isUnit_det u).mp hu
  have hr : r = !![3, X; 0, 0] - u := by rw [hA]; abel
  -- the determinant relation
  have hrel : r.det = u.det + X * u 1 0 - 3 * u 1 1 := by
    rw [hr, Matrix.det_fin_two, Matrix.det_fin_two]
    simp [Matrix.sub_apply]
    ring
  have hφ : φ r.det = φ u.det := by
    rw [hrel, map_sub, map_add, map_mul, map_mul, φ_X, φ_three]; ring
  have hφu : φ u.det = φ (u 0 0) * φ (u 1 1) - φ (u 0 1) * φ (u 1 0) := by
    rw [Matrix.det_fin_two]; simp [map_sub, map_mul]
  have hr3 : r.det = 0 ∨ IsUnit r.det := by
    have h2 : r.det * (r.det * v.det - 1) = 0 := by linear_combination hdet
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact Or.inl h3
    · exact Or.inr (IsUnit.of_mul_eq_one _ (sub_eq_zero.mp h3))
  have hφu1 : φ u.det = 1 ∨ φ u.det = -1 := by
    rcases unit_poly_int hu' with h | h <;> rw [h] <;> simp
  by_cases hEq : r.det = u.det
  · have hXc : X * u 1 0 = 3 * u 1 1 := by linear_combination hEq - hrel
    obtain ⟨h1, h2⟩ := key hXc
    rw [hφu, h1, h2] at hφu1
    simp only [mul_zero, sub_zero] at hφu1
    revert hφu1; decide
  · rcases hr3 with h0 | hunit
    · rw [h0, map_zero] at hφ
      rcases hφu1 with h | h <;> rw [h] at hφ <;> revert hφ <;> decide
    · rcases unit_poly_int hunit with hdr | hdr <;> rcases unit_poly_int hu' with hdu | hdu
      · exact hEq (hdr.trans hdu.symm)
      · rw [hdr, hdu, map_one, map_neg, map_one] at hφ; revert hφ; decide
      · rw [hdr, hdu, map_one, map_neg, map_one] at hφ; revert hφ; decide
      · exact hEq (hdr.trans hdu.symm)
