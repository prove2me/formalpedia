-- Prove2me | solution 1 for GlobalTheory.T.log_norm_sq_holomorphic_ddc_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:32:35.33531+00:00
-- url     : https://prove2.me/submissions/aa9e3a6a-993e-4b8e-848a-51d5c001cfdf

import Mathlib
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormSqHolomorphicDdcZero
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_83.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormSqHolomorphicDdcZeroStatement
import Theorems.hex_95.hex_fc.Thm_GlobalTheory_LogNormPluriharm_ddc_log_norm_sq_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] (U : Set (Pt E g)) (φ : Pt E g → ℂ), IsOpen U → DifferentiableOn ℂ φ U → (∀ P ∈ U, φ P ≠ 0) → ∀ P ∈ U, ∀ v w : Pt E g, ddc (fun Q => Real.log (‖φ Q‖ ^ 2)) P v w = 0 := by
  first | exact @GlobalTheory.LogNormPluriharm.ddc_log_norm_sq_eq_zero | exact GlobalTheory.LogNormPluriharm.ddc_log_norm_sq_eq_zero | (intros; apply GlobalTheory.LogNormPluriharm.ddc_log_norm_sq_eq_zero <;> assumption)
end _root_.GlobalTheory.T
