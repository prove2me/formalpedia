-- Prove2me | solution 1 for GlobalTheory.T.forms_to_cech_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:54:54.787483+00:00
-- url     : https://prove2.me/submissions/643f415b-dfa4-4c45-a197-b01e4aa49940

import Mathlib
import Definitions.hex_d4.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormsToCechSmul
import Definitions.hex_be.hex_03.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CechDifferentialPullback_Bridge
import Definitions.hex_86.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormsToCechSmulStatement
import Theorems.hex_cc.hex_ef.Thm_GlobalTheory_CompanionTheory_OmBridge_formToCO_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits GroundTheory.Arith.SchemeCoh GlobalTheory.SheafPull CrystallineSemistableComparison CrystallineSemistableComparison.Om CrystallineSemistableComparison.Om.Cech
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) {ι : Type}
    (U : ι → X.Opens) (a j : ℕ) (r : K) (x : (Glob.formCos q U a).cx.H j),
    formToCO q U a j (r • x) = r • formToCO q U a j x := by
  first | exact @GlobalTheory.CompanionTheory.OmBridge.formToCO_smul | exact GlobalTheory.CompanionTheory.OmBridge.formToCO_smul | (intros; apply GlobalTheory.CompanionTheory.OmBridge.formToCO_smul <;> assumption)
end _root_.GlobalTheory.T
