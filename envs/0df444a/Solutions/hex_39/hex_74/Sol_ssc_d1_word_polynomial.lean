-- Prove2me | solution 1 for ssc_d1_word_polynomial
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:35.106625+00:00
-- url     : https://prove2.me/submissions/80115247-097f-4190-9c14-deabb3a78839

import Definitions.hex_eb.hex_52.Def_SscModulusSearch


theorem solution {R : Type} [CommRing R] [Nontrivial R] {n : ℕ} (w : Fin n → Bool) :
    let f := Ssc.D1.wordPolynomial (R:=R) w
    f.Monic ∧ f.natDegree=n ∧ ∀ j : ℕ, f.coeff j=Ssc.D1.monicDigit w j := by
  classical
  let f := Ssc.D1.wordPolynomial (R:=R) w
  have lower (j : ℕ) :
      (Ssc.D1.binaryPoint (R:=R) w).coeff j = if hj : j<n then (if w ⟨j,hj⟩ then 1 else 0) else 0 := by
    unfold Ssc.D1.binaryPoint
    rw [Polynomial.finsetSum_coeff]
    by_cases h : j<n
    · let i : Fin n := ⟨j,h⟩
      rw [dif_pos h,Finset.sum_eq_single i]
      · simp [i]
      · intro a _ ne
        rw [Polynomial.coeff_monomial,if_neg (fun eq => ne (Fin.ext eq))]
      · simp
    · rw [dif_neg h]
      apply Finset.sum_eq_zero
      intro a _
      rw [Polynomial.coeff_monomial,if_neg (by intro e; exact h (e ▸ a.isLt))]
  have coeff (j : ℕ) : f.coeff j=Ssc.D1.monicDigit w j := by
    unfold f Ssc.D1.wordPolynomial Ssc.D1.monicDigit
    rw [Polynomial.coeff_add,Polynomial.coeff_X_pow,lower]
    by_cases h : j<n
    · simp [h,Nat.ne_of_lt h]
    · simp [h]
  have leading : f.coeff n=1 := by simp [coeff,Ssc.D1.monicDigit]
  have degree : f.natDegree=n := by
    apply le_antisymm
    · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      simp [coeff,Ssc.D1.monicDigit,Nat.not_lt.mpr hi.le,Nat.ne_of_gt hi]
    · exact Polynomial.le_natDegree_of_ne_zero (leading ▸ one_ne_zero)
  refine ⟨?_,degree,coeff⟩
  change f.coeff f.natDegree=1
  rwa [degree]
