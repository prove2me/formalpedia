-- Prove2me | solution 1 for GlobalTheory.T.form_at_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:42:23.716013+00:00
-- url     : https://prove2.me/submissions/9adb85e1-23ca-4c86-b769-f892837fb2f9

import Mathlib
import Definitions.hex_3f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormAtContinuous
import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_2d.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormAtContinuousStatement
import Theorems.hex_2c.hex_c5.Thm_GlobalTheory_formAt_continuousOn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) (P : LocPot X) (ψ : OpenPartialHomeomorph X (Fin e → ℂ)), IsPotential A P → IsCompatChart A ψ → ContinuousOn (fun p : (Fin e → ℂ) × (Fin e → ℂ) => formAt ψ P p.1 p.2) (ψ.target ×ˢ Set.univ) := by
  first | exact @GlobalTheory.formAt_continuousOn | exact GlobalTheory.formAt_continuousOn | (intros; apply GlobalTheory.formAt_continuousOn <;> assumption)
end _root_.GlobalTheory.T
