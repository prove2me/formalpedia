-- Prove2me | solution 1 for GlobalTheory.T.isLattice_traceDual_and_traceDual_traceDual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:21:40.926145+00:00
-- url     : https://prove2.me/submissions/cac8663a-8986-4413-bc38-84b92a9e267d

import Mathlib
import Definitions.hex_d1.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLatticeTraceDualAndTraceDualTraceDual
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_fb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetDetNormPos
import Definitions.hex_7c.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLatticeTraceDualAndTraceDualTraceDualStatement
import Theorems.hex_5d.hex_4d.Thm_GlobalTheory_MeanDual_Alg_isLattice_trDual_and_trDual_trDual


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
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (j : ℕ) (Λ : Submodule (𝓞 E) (Fin j → E)), Submodule.IsLattice E Λ → Submodule.IsLattice E (trDual E j Λ) ∧ trDual E j (trDual E j Λ) = Λ := by
  first | exact @GlobalTheory.MeanDual.Alg.isLattice_trDual_and_trDual_trDual | exact GlobalTheory.MeanDual.Alg.isLattice_trDual_and_trDual_trDual | (intros; apply GlobalTheory.MeanDual.Alg.isLattice_trDual_and_trDual_trDual <;> assumption)
end _root_.GlobalTheory.T
