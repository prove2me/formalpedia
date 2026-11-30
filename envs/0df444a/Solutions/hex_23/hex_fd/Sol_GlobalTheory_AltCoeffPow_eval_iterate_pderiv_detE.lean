-- Prove2me | solution 1 for GlobalTheory.AltCoeffPow.eval_iterate_pderiv_detE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:39:16.871811+00:00
-- url     : https://prove2.me/submissions/02aa63b1-2813-44e8-98ec-7b98126425ae

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_e0.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingCoefficientFormula
import Theorems.hex_7c.hex_c3.Thm_GlobalTheory_AltCoeffPow_iterate_pderiv_monomial
import Theorems.hex_72.hex_04.Thm_GlobalTheory_AltCoeffPow_iterate_pderiv_sum
import Theorems.hex_e4.hex_d7.Thm_GlobalTheory_AltCoeffPow_detE_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
open GlobalTheory GlobalTheory.AltCoeffPow
namespace GlobalTheory.AltCoeffPow
theorem _root_.solution {N : ℕ} (n : Fin N → ℕ) (v : Fin N → ℝ) (i : Fin N) (m : ℕ) :
    eval v ((pderiv i)^[m] (detE n)) = ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ∏ j, dv (Finsupp.single i m j) (n (σ j)) (v j) := by
  rw [detE_eq, iterate_pderiv_sum, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [iterate_pderiv_monomial, eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  have h : ∏ j, ((n (σ j)).descFactorial (Finsupp.single i m j) : ℝ) =
      ((n (σ i)).descFactorial m : ℝ) := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [Finsupp.single_eq_of_ne hj]
    · simp
  simp only [dv, Finset.prod_mul_distrib, h, Finsupp.tsub_apply,
    Finsupp.coe_equivFunOnFinite_symm, mul_assoc]
end GlobalTheory.AltCoeffPow
