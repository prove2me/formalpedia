-- Prove2me | solution 1 for HodgeComputer.PolarizedK3Remainder.normalChart_X0X3_pow_five_legal
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-28T08:53:11.292929+00:00
-- url     : https://prove2.me/submissions/407b59ee-7b04-4fb3-a148-3c26efd72848

import Definitions.hex_47.hex_d1.Def_HodgeComputerPolarizedK3Remainder
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option allowUnsafeReducibility true
attribute [reducible] HodgeComputer.PolarizedK3Remainder.n

noncomputable section

open HodgeComputer HodgeComputer.PolarizedK3Remainder MvPolynomial

private abbrev X0 : AmbientPoly n := X (R := ℂ) (0 : Fin 6)
private abbrev X3 : AmbientPoly n := X (R := ℂ) (3 : Fin 6)

/-- Point with \(X_0=X_3=0\) and remaining coordinates \(1\). -/
private def pt : Fin 6 → ℂ := ![0, 1, 1, 0, 1, 1]

private lemma pt_0 : pt 0 = 0 := rfl
private lemma pt_1 : pt 1 = 1 := rfl
private lemma pt_2 : pt 2 = 1 := rfl
private lemma pt_3 : pt 3 = 0 := rfl
private lemma pt_4 : pt 4 = 1 := rfl
private lemma pt_5 : pt 5 = 1 := rfl

private lemma eval_pt_X0 : eval pt X0 = 0 := by simp [X0, eval_X, pt_0]
private lemma eval_pt_X3 : eval pt X3 = 0 := by simp [X3, eval_X, pt_3]

private lemma eval_pt_F_ne : eval pt F ≠ 0 := by
  simp only [F, map_add, map_mul, map_pow, map_ofNat, eval_C, eval_X,
    pt_0, pt_1, pt_2, pt_3, pt_4, pt_5]
  norm_num

private lemma not_X0_dvd_F : ¬ X0 ∣ F := by
  intro h
  obtain ⟨q, hq⟩ := h
  have : eval pt F = 0 := by rw [hq, eval_mul, eval_pt_X0, zero_mul]
  exact eval_pt_F_ne this

private lemma not_X3_dvd_F : ¬ X3 ∣ F := by
  intro h
  obtain ⟨q, hq⟩ := h
  have : eval pt F = 0 := by rw [hq, eval_mul, eval_pt_X3, zero_mul]
  exact eval_pt_F_ne this

private lemma isRelPrime_F_X0X3_pow_five :
    IsRelPrime F ((X0 * X3) ^ 5) := by
  rw [isRelPrime_comm]
  refine (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors
      (pow_ne_zero 5 (mul_ne_zero (X_ne_zero (0 : Fin 6)) (X_ne_zero (3 : Fin 6))))).mpr ?_
  intro d hdPow hdF hdPrime
  have hdProd : d ∣ X0 * X3 := hdPrime.dvd_of_dvd_pow hdPow
  -- d prime divides a product ⇒ divides a factor
  have hfac := hdPrime.dvd_or_dvd hdProd
  cases hfac with
  | inl h0 =>
      have hAssoc : Associated d X0 :=
        (hdPrime.dvd_prime_iff_associated (X_prime (i := (0 : Fin 6)))).mp h0
      exact not_X0_dvd_F (hAssoc.symm.dvd.trans hdF)
  | inr h3 =>
      have hAssoc : Associated d X3 :=
        (hdPrime.dvd_prime_iff_associated (X_prime (i := (3 : Fin 6)))).mp h3
      exact not_X3_dvd_F (hAssoc.symm.dvd.trans hdF)

theorem solution :
    let S : AmbientPoly n :=
      ((MvPolynomial.X (R := ℂ) (0 : Fin 6)) * (MvPolynomial.X (R := ℂ) (3 : Fin 6))) ^ (5 : ℕ)
    S ≠ 0 ∧ S.IsHomogeneous 10 ∧ IsRelPrime F S := by
  refine ⟨?_, ?_, ?_⟩
  · exact pow_ne_zero 5 (mul_ne_zero (X_ne_zero (0 : Fin 6)) (X_ne_zero (3 : Fin 6)))
  · have h0 := (isHomogeneous_X (R := ℂ) (0 : Fin 6))
    have h3 := (isHomogeneous_X (R := ℂ) (3 : Fin 6))
    have hmul := h0.mul h3
    -- deg (X0*X3)=2, raised to 5 → deg 10
    simpa using hmul.pow 5
  · exact isRelPrime_F_X0X3_pow_five
