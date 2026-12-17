-- Prove2me | solution 1 for Sublemma.MO.mo_346123
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T23:58:18.333718+00:00
-- url     : https://prove2.me/submissions/0bd14330-a66e-4104-8354-e71a9cb036ed

import Mathlib

set_option autoImplicit false

/-!
# Smith normal form of `[[p, 0], [x, p]]`

* If `p ∣ x`, say `x = p x'`, then `gcd(x, p) = p` and one row operation gives `diag(p, p)`:
  `[[1, 0], [-x', 1]] * M = diag(p, p)`.
* Otherwise `gcd(x, p) = 1`; take `u, v` with `x u + p v = 1`. Then
  `[[v, u], [-x, p]] * M = [[1, u p], [0, p^2]]` and a column operation removes `u p`.
-/

namespace OMA.B346123

theorem diag2 (a b : ℤ) : Matrix.diagonal ![a, b] = !![a, 0; 0, b] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem case_dvd (p x' : ℤ) :
    !![1, 0; -x', 1] * !![p, 0; p * x', p] * (1 : Matrix (Fin 2) (Fin 2) ℤ) = !![p, 0; 0, p] := by
  rw [Matrix.mul_one, Matrix.mul_fin_two]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem case_coprime (p x u v : ℤ) (hb : x * u + p * v = 1) :
    !![v, u; -x, p] * !![p, 0; x, p] * !![1, -(u * p); 0, 1] = !![1, 0; 0, p ^ 2] := by
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
  have e1 : v * p + u * x = 1 := by linear_combination hb
  have e2 : (v * p + u * x) * -(u * p) + (v * 0 + u * p) * 1 = 0 := by
    linear_combination (-(u * p)) * hb
  have e3 : -x * p + p * x = 0 := by ring
  have e4 : (-x * p + p * x) * -(u * p) + (-x * 0 + p * p) * 1 = p ^ 2 := by ring
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith

end OMA.B346123

open OMA.B346123 in
theorem solution : ∀ (p : ℕ), p.Prime → ∀ x : ℤ,
    ∃ U V : Matrix (Fin 2) (Fin 2) ℤ, IsUnit U.det ∧ IsUnit V.det ∧
      U * !![(p : ℤ), 0; x, (p : ℤ)] * V =
        Matrix.diagonal ![(Int.gcd x p : ℤ), ((p : ℤ) ^ 2) / (Int.gcd x p : ℤ)] := by
  intro p hp x
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  by_cases hdiv : (p : ℤ) ∣ x
  · obtain ⟨x', rfl⟩ := hdiv
    have h1 : ((Int.gcd ((p : ℤ) * x') (p : ℤ) : ℕ) : ℤ) ∣ (p : ℤ) := Int.gcd_dvd_right _ _
    have h2 : (p : ℤ) ∣ ((Int.gcd ((p : ℤ) * x') (p : ℤ) : ℕ) : ℤ) :=
      Int.dvd_coe_gcd (dvd_mul_right _ _) dvd_rfl
    have hg : Int.gcd ((p : ℤ) * x') (p : ℤ) = p :=
      Nat.dvd_antisymm (Int.natCast_dvd_natCast.mp h1) (Int.natCast_dvd_natCast.mp h2)
    have hq : (p : ℤ) ^ 2 / (p : ℤ) = p := by
      rw [sq, Int.mul_ediv_cancel _ hp0]
    refine ⟨!![1, 0; -x', 1], 1, ?_, ?_, ?_⟩
    · rw [Matrix.det_fin_two_of]
      simp
    · simp
    · rw [hg, hq, diag2]
      exact case_dvd p x'
  · have hnd : ¬ p ∣ x.natAbs := fun h => hdiv (Int.natCast_dvd.mpr h)
    have hg : Int.gcd x (p : ℤ) = 1 := by
      have hc : Nat.Coprime x.natAbs p :=
        Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd)
      show Nat.gcd x.natAbs (p : ℤ).natAbs = 1
      rw [Int.natAbs_natCast]
      exact hc
    have hb := Int.gcd_eq_gcd_ab x (p : ℤ)
    rw [hg] at hb
    have hb' : x * Int.gcdA x p + (p : ℤ) * Int.gcdB x p = 1 := by
      rw [← hb]
      simp
    refine ⟨!![Int.gcdB x p, Int.gcdA x p; -x, p], !![1, -(Int.gcdA x p * p); 0, 1], ?_, ?_, ?_⟩
    · rw [Matrix.det_fin_two_of]
      have e : Int.gcdB x p * (p : ℤ) - Int.gcdA x p * -x = 1 := by linear_combination hb'
      rw [e]
      exact isUnit_one
    · rw [Matrix.det_fin_two_of]
      simp
    · rw [hg, diag2]
      have hq : (p : ℤ) ^ 2 / ((1 : ℕ) : ℤ) = (p : ℤ) ^ 2 := by simp
      rw [hq]
      simpa using case_coprime (p : ℤ) x (Int.gcdA x p) (Int.gcdB x p) hb'
