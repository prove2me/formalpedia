-- Prove2me | Definitions.hex_09.hex_e0.Def_RNotes_PartIII_Chapter06_EtaThetaWeightedBridge
-- name    : RNotes_PartIII_Chapter06_EtaThetaWeightedBridge
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T20:19:41.97287+00:00
-- url     : https://prove2.me/theorems/09e0f1cc-b1bf-5de0-82cc-fef49eb101c8
-- title:
--   Lost Notebook formalization support module PartIII.Chapter06.EtaThetaWeightedBridge
-- statement:
--   Support module `RNotes.PartIII.Chapter06.EtaThetaWeightedBridge` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 4 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter06.EtaThetaWeightedBridge of the rnote repository at 0b235231.

import Definitions.hex_1f.hex_a7.Def_RNotes_PartIII_Chapter06_EtaThetaDerivative

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-! Exact literal bridge to the pinned repository's weighted cubic series.
No weighted-cube identity is assumed here. -/

namespace RNotes.PartIII.Chapter06.EtaThetaDerivative
open Complex

/-- The literal summand of pinned `RNotes.JacobiWeightedCube.weightedTerm`.
The natural triangular exponent is kept exactly, including negative n. -/
noncomputable def weightedTermLiteral (q : ℂ) (n : ℤ) : ℂ :=
  (n.negOnePow : ℂ) * (n : ℂ) * q ^ (n * (n + 1) / 2).toNat

theorem triangular_twice (n : ℤ) :
    (2 : ℂ) * ((n * (n + 1) / 2).toNat : ℂ) = (n : ℂ) * ((n : ℂ) + 1) := by
  have hnonneg : 0 ≤ n * (n + 1) / 2 := by
    apply Int.ediv_nonneg _ (by norm_num)
    by_cases hn : 0 ≤ n
    · exact mul_nonneg hn (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have hi : (2 : ℤ) * ((n * (n + 1) / 2).toNat : ℤ) = n * (n + 1) := by
    rw [Int.toNat_of_nonneg hnonneg, mul_comm]
    exact Int.ediv_mul_cancel (Int.two_dvd_mul_add_one n)
  exact_mod_cast hi

theorem theta_derivative_term_eq_weighted (τ : ℂ) (n : ℤ) :
    jacobiTheta₂'_term n (halfPeriod τ) τ =
      (2 * (Real.pi : ℂ) * I) *
        weightedTermLiteral (exp (2 * (Real.pi : ℂ) * I * τ)) n := by
  have he : 2 * (Real.pi : ℂ) * I * n * halfPeriod τ + (Real.pi : ℂ) * I * n ^ 2 * τ =
      (n : ℂ) * ((Real.pi : ℂ) * I) +
        ((n * (n + 1) / 2).toNat : ℂ) * (2 * (Real.pi : ℂ) * I * τ) := by
    unfold halfPeriod
    linear_combination -(Real.pi : ℂ) * I * τ * triangular_twice n
  unfold jacobiTheta₂'_term jacobiTheta₂_term weightedTermLiteral
  rw [he, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I,
    Complex.exp_nat_mul, ← Int.cast_negOnePow ℂ n]
  ring

/-- The exact series bridge. It uses only termwise equality, so it requires
no new reindexing or exchange of a derivative with an infinite product. -/
theorem derivativeKernel_eq_weightedSeries (τ : ℂ) :
    derivativeKernel τ =
      (2 * (Real.pi : ℂ) * I) * exp ((Real.pi : ℂ) * I * τ / 4) *
        ∑' n : ℤ, weightedTermLiteral (exp (2 * (Real.pi : ℂ) * I * τ)) n := by
  unfold derivativeKernel jacobiTheta₂'
  simp_rw [theta_derivative_term_eq_weighted]
  rw [tsum_mul_left]
  ring

end RNotes.PartIII.Chapter06.EtaThetaDerivative


