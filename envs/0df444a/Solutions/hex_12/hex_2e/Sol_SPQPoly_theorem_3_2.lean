-- Prove2me | solution 1 for SPQPoly.theorem_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-29T08:41:04.26592+00:00
-- url     : https://prove2.me/submissions/932d8e14-ee87-42d4-84b1-007f94c1ee5b

import Definitions.hex_90.hex_55.Def_SPQPoly_NSPQ
import Definitions.hex_d9.hex_47.Def_SPQPoly_SigmaSPQ
import Theorems.hex_6b.hex_d5.Thm_SPQPoly_claim_3_2_1
import Theorems.hex_d2.hex_63.Thm_SPQPoly_claim_3_2_2
import Theorems.hex_1c.hex_df.Thm_SPQPoly_p32_not_sos

open MvPolynomial SPQPoly

private abbrev P := MvPolynomial (Fin 2) ℝ

-- Separate the two univariate parts from the single mixed quadratic term.
private theorem spq_p32 : IsSPQ p32 := by
  let u : Fin 2 → Polynomial ℝ :=
    ![Polynomial.C 17 * Polynomial.X ^ 6 - Polynomial.C 20 * Polynomial.X ^ 4 +
        Polynomial.C 7 * Polynomial.X ^ 2 + Polynomial.C 18 * Polynomial.X,
      Polynomial.C 18 * Polynomial.X ^ 4 - Polynomial.C 19 * Polynomial.X ^ 2 -
        Polynomial.C 19 * Polynomial.X + Polynomial.C 21]
  let q : P := -(C (20 : ℝ) * X 0 * X 1)
  refine ⟨∑ i, Polynomial.aeval (X i : P) (u i), q, ⟨u, rfl⟩, ?_, ?_⟩
  · dsimp only [q]
    rw [totalDegree_neg]
    calc
      _ ≤ (C (20 : ℝ) * X 0 : P).totalDegree + (X 1 : P).totalDegree := totalDegree_mul _ _
      _ ≤ ((C (20 : ℝ) : P).totalDegree + (X 0 : P).totalDegree) +
            (X 1 : P).totalDegree := Nat.add_le_add_right (totalDegree_mul _ _) _
      _ = 2 := by simp
  · simp [p32, u, q, Fin.sum_univ_two]
    ring

private theorem degree_p32 : p32.totalDegree = 6 := by
  apply le_antisymm
  · simp only [p32, X_pow_eq_monomial, sub_eq_add_neg]
    simp only [X, C_apply, monomial_mul]
    iterate 8 refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    all_goals
      try rw [totalDegree_neg]
      apply (totalDegree_monomial_le _ _).trans
      first
      | solve | simp
      | change Finsupp.degree (_ : Fin 2 →₀ ℕ) ≤ 6
        rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
        simp (config := { decide := true })
  · have hc : coeff (Finsupp.single 0 6) p32 = 17 := by
      simp only [p32, X_pow_eq_monomial]
      simp only [X, C_apply, monomial_mul, coeff_add, coeff_sub, coeff_monomial, zero_add]
      simp (config := { decide := true }) [Finsupp.ext_iff, Fin.forall_fin_two]
    have hm : Finsupp.single 0 6 ∈ p32.support := mem_support_iff.mpr (by rw [hc]; norm_num)
    simpa using le_totalDegree hm

-- The formal partial derivative agrees with differentiation along a coordinate line.
private theorem partial_at (p : P) (z : Fin 2 → ℝ) (i : Fin 2) :
    HasDerivAt (fun t : ℝ => eval (Function.update z i t) p) (eval z (pderiv i p)) (z i) := by
  induction p using MvPolynomial.induction_on with
  | C r => simpa [pderiv_C] using (hasDerivAt_const (z i) r)
  | add p q hp hq => simpa only [map_add, Pi.add_def] using hp.add hq
  | mul_X p j hp =>
    by_cases h : j = i
    · subst j
      simpa [pderiv_mul, Pi.mul_def, mul_comm, add_comm] using hp.mul (hasDerivAt_id (z i))
    · simpa [pderiv_mul, Function.update_of_ne h, h, Pi.mul_def, mul_comm] using
        hp.mul (hasDerivAt_const (z i) (z j))

private theorem nonnegative_p32 (x : Fin 2 → ℝ) : 0 ≤ eval x p32 := by
  obtain ⟨z, hz⟩ := p32.continuous_eval.exists_forall_le claim_3_2_1
  apply (claim_3_2_2 z ?_).trans (hz x)
  intro i
  have hmin : IsLocalMin (fun t : ℝ => eval (Function.update z i t) p32) (z i) :=
    Filter.Eventually.of_forall fun t => by simpa [Function.update_eq_self] using hz (Function.update z i t)
  exact hmin.hasDerivAt_eq_zero (partial_at p32 z i)

theorem solution : p32 ∈ NSPQ 2 6 \ SigmaSPQ 2 6 := by
  exact ⟨⟨spq_p32, degree_p32, nonnegative_p32⟩, fun h => p32_not_sos h.2.2⟩
