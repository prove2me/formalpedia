-- Prove2me | solution 1 for SparseLowFactors.BoundedDeg.lemma_2_24
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T08:45:01.021327+00:00
-- url     : https://prove2.me/submissions/e5edc7e6-66c3-41c7-b819-3f4b76db0a63

import Mathlib
import Definitions.hex_b5.hex_8c.Def_SparseLowFactors_BoundedDeg_Normalization

open Polynomial

open SparseLowFactors.BoundedDeg

namespace P2M_2cf762d8

/-- The explicit sum `∑ p_i s^i X^i` is the substitution `p(s X)`. -/
lemma sum_eq_comp {R : Type*} [CommRing R] (p : R[X]) (s : R) :
    ∑ i ∈ Finset.range (p.natDegree + 1), C (p.coeff i * s ^ i) * X ^ i = p.comp (C s * X) := by
  rw [comp_eq_sum_left, sum_over_range]
  · apply Finset.sum_congr rfl
    intro i _
    rw [mul_pow, ← C_pow, ← mul_assoc, ← C_mul]
  · intro i
    simp

/-- `C f_0 * revNormalize f = f(f_0 X)`. -/
lemma C_coeff_zero_mul_revNormalize {R : Type*} [CommRing R] (f : R[X]) :
    C (f.coeff 0) * SparseLowFactors.BoundedDeg.revNormalize f = f.comp (C (f.coeff 0) * X) := by
  rw [← sum_eq_comp, Finset.sum_range_succ', SparseLowFactors.BoundedDeg.revNormalize, mul_add,
    Finset.mul_sum, add_comm]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc, ← C_mul, pow_succ]
    congr 2
    ring
  · simp

/-- If `p_0 ∣ s`, then `C p_0` divides `∑ p_i s^i X^i`. -/
lemma C_dvd_sum {R : Type*} [CommRing R] (p : R[X]) (s : R) (hs : p.coeff 0 ∣ s) :
    C (p.coeff 0) ∣ ∑ i ∈ Finset.range (p.natDegree + 1), C (p.coeff i * s ^ i) * X ^ i := by
  apply Finset.dvd_sum
  intro i _
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · apply Dvd.dvd.mul_right
    apply _root_.map_dvd C
    apply Dvd.dvd.mul_left
    exact hs.trans (dvd_pow_self s hi.ne')

end P2M_2cf762d8

open P2M_2cf762d8

theorem solution (F : Type) [Field F] (n : ℕ) (f g : Polynomial (MvPolynomial (Fin n) F))
    (hf : f.coeff 0 ≠ 0) (hg : g.coeff 0 ≠ 0) (hdiv : g ∣ f) :
    ∃ gtil : Polynomial (MvPolynomial (Fin n) F),
      C (g.coeff 0) * gtil =
        ∑ i ∈ Finset.range (g.natDegree + 1), C (g.coeff i * f.coeff 0 ^ i) * X ^ i ∧
      gtil ∣ revNormalize f := by
  obtain ⟨h, rfl⟩ := hdiv
  have h0 : (g * h).coeff 0 = g.coeff 0 * h.coeff 0 := mul_coeff_zero g h
  obtain ⟨gtil, hgtil⟩ := C_dvd_sum g ((g * h).coeff 0) (by rw [h0]; exact dvd_mul_right _ _)
  obtain ⟨htil, hhtil⟩ := C_dvd_sum h ((g * h).coeff 0) (by rw [h0]; exact dvd_mul_left _ _)
  refine ⟨gtil, hgtil.symm, ?_⟩
  have key : C ((g * h).coeff 0) * SparseLowFactors.BoundedDeg.revNormalize (g * h) =
      C ((g * h).coeff 0) * (gtil * htil) := by
    rw [C_coeff_zero_mul_revNormalize, mul_comp, ← sum_eq_comp, ← sum_eq_comp, hgtil, hhtil]
    conv_rhs => rw [h0]
    rw [C_mul]
    ring
  have hC : C ((g * h).coeff 0) ≠ 0 := by rwa [Ne, C_eq_zero]
  rw [mul_left_cancel₀ hC key]
  exact dvd_mul_right _ _

