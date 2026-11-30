-- Prove2me | solution 1 for GlobalTheory.FlagPoly.linForm_pow_eq_sum_monomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:44:51.811108+00:00
-- url     : https://prove2.me/submissions/310bca66-f721-48fb-aedb-f3a293736906

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_f6.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinFormPowEqSumMonomial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagPoly
namespace GlobalTheory.FlagPoly
theorem _root_.solution {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ → ℝ) (d : ℕ) :
    (∑ x : σ, a x • (X x : MvPolynomial σ ℝ)) ^ d =
      ∑ m ∈ Finset.finsuppAntidiag (Finset.univ : Finset σ) d,
        ((Nat.multinomial Finset.univ m : ℝ) * ∏ x, a x ^ m x) • (monomial m 1 : MvPolynomial σ ℝ) := by
  ext s
  rw [coeff_linearCombination_X_pow_of_fintype, coeff_sum]
  simp only [coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq', Finsupp.sum_fintype _ _ (fun _ => rfl),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _)]
  simp [Finset.mem_finsuppAntidiag]
end GlobalTheory.FlagPoly
