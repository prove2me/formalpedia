-- Prove2me | solution 1 for ssc_d1_linear_substitution
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:21.820161+00:00
-- url     : https://prove2.me/submissions/120148b9-6b6f-497b-bdfb-a6e7ba2145d0

import Definitions.hex_20.hex_49.Def_SscTowerJets
private theorem projectCoeff {A : Type} [CommRing A] [Algebra ℚ A] (φ : A →ₗ[ℚ] ℚ)
    (F : Polynomial A) (k : ℕ) : (Ssc.D1.projectPolynomial φ F).coeff k=φ (F.coeff k) := rfl

private theorem projectAdd {A : Type} [CommRing A] [Algebra ℚ A] (φ : A →ₗ[ℚ] ℚ)
    (P Q : Polynomial A) : Ssc.D1.projectPolynomial φ (P+Q)=
      Ssc.D1.projectPolynomial φ P+Ssc.D1.projectPolynomial φ Q := by
  ext k
  simp [projectCoeff,Polynomial.coeff_add]

private theorem projectMonomial {A : Type} [CommRing A] [Algebra ℚ A] (φ : A →ₗ[ℚ] ℚ)
    (n : ℕ) (c : A) : Ssc.D1.projectPolynomial φ (Polynomial.monomial n c)=Polynomial.monomial n (φ c) := by
  ext k
  by_cases eq : n=k <;> simp [projectCoeff,Polynomial.coeff_monomial,eq]

theorem solution {A : Type} [CommRing A] [Algebra ℚ A] (φ : A →ₗ[ℚ] ℚ)
    (F : Polynomial A) (T : Polynomial ℚ) :
    Ssc.D1.projectPolynomial φ (F.comp (T.map (algebraMap ℚ A)))=(Ssc.D1.projectPolynomial φ F).comp T := by
  induction F using Polynomial.induction_on' with
  | add s t hs ht => simp [Polynomial.add_comp,projectAdd,hs,ht]
  | monomial n c =>
    rw [projectMonomial]
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp,Polynomial.C_comp,
      Polynomial.pow_comp,Polynomial.X_comp]
    ext k
    rw [projectCoeff,Polynomial.coeff_C_mul, ← Polynomial.map_pow,Polynomial.coeff_map,
      Polynomial.coeff_C_mul]
    rw [mul_comm c,← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
