-- Prove2me | solution 1 for GlobalTheory.T.besselSchur_translated_matrixCoefficient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:37:11.805138+00:00
-- url     : https://prove2.me/submissions/4ffdd280-c043-48c4-a039-5163d9344936

import Mathlib
import Definitions.hex_23.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSchurTranslatedMatrixCoefficient
import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_ee.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSchurTranslatedMatrixCoefficientStatement
import Theorems.hex_e9.hex_9c.Thm_GlobalTheory_SgInf_schur_translated_coef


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
theorem _root_.solution : ∀ (k r : ℕ) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (σ : Mat k r → (H →L[ℂ] H)) (w : H) (a : ℝ) (μG : Measure (Mt k r)) (d : ℝ), Std σ w a μG d → ∀ u u₁ v : H, ∀ t ∈ GG k r, ∫ y, coef σ u v (Matrix.of y) * star (coef σ u₁ v (t * Matrix.of y)) ∂μG = ⟪u₁, u⟫_ℂ * ⟪v, σ t⁻¹ v⟫_ℂ / (d : ℂ) := by
  first | exact @GlobalTheory.SgInf.schur_translated_coef | exact GlobalTheory.SgInf.schur_translated_coef | (intros; apply GlobalTheory.SgInf.schur_translated_coef <;> assumption)
end _root_.GlobalTheory.T
