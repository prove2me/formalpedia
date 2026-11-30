-- Prove2me | solution 1 for GlobalTheory.T.besselFormalDegree_eq_of_schurOrthogonality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:38:59.243161+00:00
-- url     : https://prove2.me/submissions/31846e9a-3663-4015-bfed-717a18494655

import Mathlib
import Definitions.hex_04.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFormalDegreeEqOfSchurOrthogonality
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_cf.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFormalDegreeEqOfSchurOrthogonalityStatement
import Theorems.hex_59.hex_b3.Thm_GlobalTheory_SgInf_fdegH_eq_of_schurH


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
theorem _root_.solution : ∀ (k r : ℕ) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (σ : Mat k r → (H →L[ℂ] H)) (μG : Measure (Mt k r)) (d : ℝ) (w : H), SchurH μG σ d → w ≠ 0 → fdegH μG σ w = d := by
  first | exact @GlobalTheory.SgInf.fdegH_eq_of_schurH | exact GlobalTheory.SgInf.fdegH_eq_of_schurH | (intros; apply GlobalTheory.SgInf.fdegH_eq_of_schurH <;> assumption)
end _root_.GlobalTheory.T
