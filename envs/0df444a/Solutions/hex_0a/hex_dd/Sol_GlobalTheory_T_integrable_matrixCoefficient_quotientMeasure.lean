-- Prove2me | solution 1 for GlobalTheory.T.integrable_matrixCoefficient_quotientMeasure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:26:19.694322+00:00
-- url     : https://prove2.me/submissions/a17de981-11be-4c31-9472-3130a17ebd82

import Mathlib
import Definitions.hex_fd.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegrableMatrixCoefficientQuotientMeasure
import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_06.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegrableMatrixCoefficientQuotientMeasureStatement
import Theorems.hex_e9.hex_19.Thm_GlobalTheory_SgInf_integrable_Afun_quotMeas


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
theorem _root_.solution : ∀ (k r : ℕ) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp] [CompleteSpace Wp] (σ : Mat k r → (H →L[ℂ] H)) (w : H) (a : ℝ) (μG : Measure (Mt k r)) (d : ℝ) (z : Fin (2 * r + k + 1) → ℂ) (c : Fin r → ℂ) (π : Mat k r → (Wp →L[ℂ] Wp)) (μS : Measure (Mt k r)), Std σ w a μG d → Side z π μS → ∀ ν : Measure (Mt k r), IsQuotMeas μG μS ν → ∀ u ∈ DD σ w, ∀ v ∈ DD σ w, ∀ ξ : Wp, Integrable (fun x : Mt k r => Afun (psiGen k r z c) π μS σ u v ξ (Matrix.of x)) ν := by
  first | exact @GlobalTheory.SgInf.integrable_Afun_quotMeas | exact GlobalTheory.SgInf.integrable_Afun_quotMeas | (intros; apply GlobalTheory.SgInf.integrable_Afun_quotMeas <;> assumption)
end _root_.GlobalTheory.T
