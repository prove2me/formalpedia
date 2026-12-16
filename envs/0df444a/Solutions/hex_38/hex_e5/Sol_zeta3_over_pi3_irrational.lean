-- Prove2me | solution 1 for zeta3_over_pi3_irrational
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T11:23:51.267768+00:00
-- url     : https://prove2.me/submissions/6a453537-eb96-4750-8919-0e3ee833d6f9
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_29.hex_ad.Thm_OAI_NumberTheory_Transcendence_MixedTate_Hoffman_algebraicIndependent_pi_oddZeta

namespace OddZetaBridge

open OAI.NumberTheory.Transcendence.MixedTate.Hoffman

local notation "ℚ̄" => algebraicClosure ℚ ℂ

/-- `ζ(3)` is real: it equals the coercion of its real part. -/
lemma riemannZeta_three_re : ((riemannZeta 3).re : ℂ) = riemannZeta 3 := by
  rw [← Complex.conj_eq_iff_re, ← riemannZeta_conj]
  congr 1
  exact Complex.conj_ofReal 3 |>.trans (by norm_num)

/-- `ζ(3)` is not `q π³` for any rational `q`, from the algebraic independence of `π, ζ(3)`. -/
lemma riemannZeta_three_ne_rat_mul_pi_cube (q : ℚ) :
    riemannZeta 3 ≠ (q : ℂ) * (Real.pi : ℂ) ^ 3 := by
  intro h
  have hind := algebraicIndependent_pi_oddZeta
  let P : MvPolynomial (Option ℕ) ℚ̄ :=
    MvPolynomial.X (some 0) - MvPolynomial.C (algebraMap ℚ ℚ̄ q) * MvPolynomial.X none ^ 3
  have hP : MvPolynomial.aeval (fun
      | (none : Option ℕ) => (Real.pi : ℂ)
      | some n => riemannZeta (2 * n + 3)) P = 0 := by
    simp only [P, map_sub, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
    have h3 : riemannZeta (2 * ((0 : ℕ) : ℂ) + 3) = riemannZeta 3 := by norm_num
    rw [h3, h]
    simp
  have h0 := hind.eq_zero_of_aeval_eq_zero P hP
  have hne : (Finsupp.single (none : Option ℕ) 3) ≠ Finsupp.single (some 0) 1 := by
    intro he
    have := congrArg (fun f : Option ℕ →₀ ℕ => f none) he
    simp at this
  have hc := congrArg (MvPolynomial.coeff (Finsupp.single (some 0) 1)) h0
  simp only [P, MvPolynomial.coeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_zero] at hc
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, if_neg hne] at hc
  simp at hc

end OddZetaBridge

theorem solution :
    Irrational ((riemannZeta 3).re / Real.pi ^ 3) := by
  rintro ⟨q, hq⟩
  apply OddZetaBridge.riemannZeta_three_ne_rat_mul_pi_cube q
  have hpi : (Real.pi : ℝ) ^ 3 ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
  have hre : (riemannZeta 3).re = q * Real.pi ^ 3 := by
    rw [hq]; field_simp
  rw [← OddZetaBridge.riemannZeta_three_re, hre]
  push_cast; ring
