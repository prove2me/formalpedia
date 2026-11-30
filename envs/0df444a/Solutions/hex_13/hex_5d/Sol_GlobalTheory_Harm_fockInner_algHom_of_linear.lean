-- Prove2me | solution 1 for GlobalTheory.Harm.fockInner_algHom_of_linear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T22:28:41.248098+00:00
-- url     : https://prove2.me/submissions/ed791711-2762-462a-9e83-540a032db615

import Mathlib
import Definitions.hex_a8.hex_25.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_SumFinsuppAntidiagProdPowDivMultiFactorial
import Definitions.hex_e1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMinorProdEqSmulColActBasePoly
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_c9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EventuallyExistsMulIsLowerTriangular
import Theorems.hex_ba.hex_30.Thm_GlobalTheory_Harm_pderiv_algHom_of_linear
import Theorems.hex_be.hex_72.Thm_GlobalTheory_Harm_constantCoeff_algHom_of_linear
import Theorems.hex_57.hex_37.Thm_GlobalTheory_MvPoly_fockInner_X_mul_left
import Theorems.hex_89.hex_45.Thm_GlobalTheory_MvPoly_fockInner_monomial_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Topology Filter
open GlobalTheory.MvPoly
open GlobalTheory GlobalTheory.Harm
variable {σ τ : Type*} [Fintype σ] [Fintype τ]
namespace GlobalTheory.Harm
theorem _root_.solution (F : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial τ ℂ)
    (G : MvPolynomial τ ℂ →ₐ[ℂ] MvPolynomial σ ℂ) (M : σ → τ → ℂ)
    (hF : ∀ i, F (X i) = ∑ j, M i j • X j) (hG : ∀ j, G (X j) = ∑ i, star (M i j) • X i)
    (P : MvPolynomial σ ℂ) (Q : MvPolynomial τ ℂ) : fockInner (F P) Q = fockInner P (G Q) := by
  induction P using MvPolynomial.induction_on generalizing Q with
  | C r =>
    have := constantCoeff_algHom_of_linear G _ hG Q
    rw [constantCoeff_eq] at this
    rw [algHom_C, algebraMap_eq, C_apply, C_apply, fockInner_monomial_left,
      fockInner_monomial_left, this]
    simp [constantCoeff_eq]
  | add P P' hP hP' => rw [map_add, fockInner_add_left, fockInner_add_left, hP, hP']
  | mul_X P k hP =>
    rw [mul_comm P, fockInner_X_mul_left, pderiv_algHom_of_linear G _ hG, map_mul, hF,
      Finset.sum_mul, ← fockInnerₛₗ_apply, ← fockInnerₛₗ_apply, map_sum, map_sum,
      LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [fockInnerₛₗ_apply, fockInnerₛₗ_apply, smul_mul_assoc, fockInner_smul_left,
      fockInner_smul_right, fockInner_X_mul_left, hP]
    simp
end GlobalTheory.Harm
