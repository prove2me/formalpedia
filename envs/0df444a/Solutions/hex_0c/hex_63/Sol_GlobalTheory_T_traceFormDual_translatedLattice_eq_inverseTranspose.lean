-- Prove2me | solution 1 for GlobalTheory.T.traceFormDual_translatedLattice_eq_inverseTranspose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:07:04.961195+00:00
-- url     : https://prove2.me/submissions/b4914413-e34d-4e22-bc06-4304e87077ee

import Mathlib
import Definitions.hex_96.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceFormDualTranslatedLatticeEqInverseTranspose
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_fb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetDetNormPos
import Definitions.hex_da.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceFormDualTranslatedLatticeEqInverseTransposeStatement
import Theorems.hex_81.hex_ec.Thm_GlobalTheory_MeanDual_dualAt_latAt_eq_latAt_trDual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.MeanDual
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E], IsTotallyComplex E → ∀ (j : ℕ) (Λ : Submodule (𝓞 E) (Fin j → E)), Submodule.IsLattice E Λ → ∀ g : MatInf E j, 0 < detNorm E j g → dualAt E j (latAt E j Λ g) = latAt E j (trDual E j Λ) (invT E j g) := by
  first | exact @GlobalTheory.MeanDual.dualAt_latAt_eq_latAt_trDual | exact GlobalTheory.MeanDual.dualAt_latAt_eq_latAt_trDual | (intros; apply GlobalTheory.MeanDual.dualAt_latAt_eq_latAt_trDual <;> assumption)
end _root_.GlobalTheory.T
