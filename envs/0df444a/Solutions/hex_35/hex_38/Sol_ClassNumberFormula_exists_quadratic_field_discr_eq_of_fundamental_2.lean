-- Prove2me | solution 2 for ClassNumberFormula.exists_quadratic_field_discr_eq_of_fundamental
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-29T23:11:38.513702+00:00
-- url     : https://prove2.me/submissions/7f12ce66-b034-425f-9244-a9e52c1933d3

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Theorems.hex_f7.hex_67.Thm_ClassNumberFormula_quadratic_adjoinRoot_discr

open NumberField NumberField.InfinitePlace
open ClassNumberFormula

theorem solution (d : ℤ) (hd : IsFundamentalDiscriminant d) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      Module.finrank ℚ K = 2 ∧ discr K = d ∧
      (0 < d → nrRealPlaces K = 2 ∧ nrComplexPlaces K = 0) ∧
      (d < 0 → nrRealPlaces K = 0 ∧ nrComplexPlaces K = 1) := by
  rcases hd with ⟨h1, hcases⟩
  obtain ⟨m, hm_sq, hm0, hm1, hcase⟩ :
      ∃ m : ℤ, Squarefree m ∧ m ≠ 0 ∧ m ≠ 1 ∧
        ((d = m ∧ m % 4 = 1) ∨ (d = 4 * m ∧ (m % 4 = 2 ∨ m % 4 = 3))) := by
    rcases hcases with ⟨hmod, hsq⟩ | ⟨m0, heq, hm0mod, hsq⟩
    · refine ⟨d, hsq, ?_, h1, Or.inl ⟨rfl, hmod⟩⟩
      rintro rfl
      norm_num at hmod
    · refine ⟨m0, hsq, ?_, ?_, Or.inr ⟨heq, hm0mod⟩⟩
      · rintro rfl
        rcases hm0mod with h | h <;> norm_num at h
      · rintro rfl
        rcases hm0mod with h | h <;> norm_num at h
  have hnsq : ¬ IsSquare (m : ℚ) := by
    rw [Rat.isSquare_intCast_iff]
    rintro ⟨t, ht⟩
    have hunit : IsUnit t := hm_sq t ⟨1, by rw [ht, mul_one]⟩
    rcases Int.isUnit_iff.mp hunit with htu | htu <;> rw [htu] at ht <;> norm_num at ht <;> exact hm1 ht
  haveI : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) :=
    ⟨X_pow_sub_C_irreducible_of_prime Nat.prime_two
      (fun b hb => hnsq ⟨b, by rw [pow_two] at hb; exact hb.symm⟩)⟩
  have hfin : Module.finrank ℚ (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) = 2 := by
    have hne : (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)) ≠ 0 :=
      Polynomial.X_pow_sub_C_ne_zero (by norm_num) _
    rw [(AdjoinRoot.powerBasis hne).finrank, AdjoinRoot.powerBasis_dim,
      Polynomial.natDegree_X_pow_sub_C]
  have hdiscr : discr (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) = d := by
    rw [ClassNumberFormula.quadratic_adjoinRoot_discr m hm_sq hm0 hm1]
    rcases hcase with ⟨hdm, hm4⟩ | ⟨hdm, hm4⟩
    · rw [if_pos hm4]; exact hdm.symm
    · have hm41 : m % 4 ≠ 1 := by rcases hm4 with h | h <;> omega
      rw [if_neg hm41]; exact hdm.symm
  have hsum := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank
    (K := AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))
  rw [hfin] at hsum
  have hsign := NumberField.sign_discr
    (K := AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))
  rw [hdiscr] at hsign
  refine ⟨AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)), inferInstance, inferInstance,
    hfin, hdiscr, ?_, ?_⟩
  · intro hdpos
    have hs : (d).sign = 1 := Int.sign_eq_one_of_pos hdpos
    have hc : nrComplexPlaces (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) = 0 ∨
        nrComplexPlaces (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) = 1 := by omega
    rcases hc with hc | hc
    · exact ⟨by omega, hc⟩
    · rw [hc] at hsign
      norm_num [hs] at hsign
  · intro hdneg
    have hs : (d).sign = -1 := Int.sign_eq_neg_one_of_neg hdneg
    have hc : nrComplexPlaces (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) = 0 ∨
        nrComplexPlaces (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) = 1 := by omega
    rcases hc with hc | hc
    · rw [hc] at hsign
      norm_num [hs] at hsign
    · exact ⟨by omega, hc⟩
