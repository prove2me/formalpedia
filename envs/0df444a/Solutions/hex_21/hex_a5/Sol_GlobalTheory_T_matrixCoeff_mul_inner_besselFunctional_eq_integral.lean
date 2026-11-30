-- Prove2me | solution 1 for GlobalTheory.T.matrixCoeff_mul_inner_besselFunctional_eq_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:23:04.118124+00:00
-- url     : https://prove2.me/submissions/3e199d23-39aa-4cd0-9da9-2c748482db96

import Mathlib
import Definitions.hex_19.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MatrixCoeffMulInnerBesselFunctionalEqIntegral
import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_78.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MatrixCoeffMulInnerBesselFunctionalEqIntegralStatement
import Theorems.hex_75.hex_87.Thm_GlobalTheory_SgInf_coef_mul_inner_Afun_eq_integral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k r : ℕ) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp] [CompleteSpace Wp] (σ : Mat k r → (H →L[ℂ] H)) (w : H) (a : ℝ) (μG : Measure (Mt k r)) (d : ℝ) (z : Fin (2 * r + k + 1) → ℂ) (c : Fin r → ℂ) (π : Mat k r → (Wp →L[ℂ] Wp)) (μS : Measure (Mt k r)), Std σ w a μG d → Side z π μS → ∀ u ∈ DD σ w, ∀ u₁ ∈ DD σ w, ∀ v ∈ DD σ w, ∀ ξ : Wp, ∀ y : Mt k r, Matrix.of y ∈ GG k r → coef σ u v (Matrix.of y) * ⟪Afun (psiGen k r z c) π μS σ u₁ v ξ (Matrix.of y), ξ⟫_ℂ = ∫ t, coef σ u v (Matrix.of y) * star (coef σ u₁ v (Matrix.of t * Matrix.of y)) * ⟪PiS (psiGen k r z c) π (Matrix.of t)⁻¹ ξ, ξ⟫_ℂ ∂μS := by
  first | exact @GlobalTheory.SgInf.coef_mul_inner_Afun_eq_integral | exact GlobalTheory.SgInf.coef_mul_inner_Afun_eq_integral | (intros; apply GlobalTheory.SgInf.coef_mul_inner_Afun_eq_integral <;> assumption)
end _root_.GlobalTheory.T
