-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AltForm.cp_one_one_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T17:05:53.212356+00:00
-- url     : https://prove2.me/submissions/9e7e1577-08ad-4af1-909f-03a428248240

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NegOnePowBoundaryTermsCancel
import Definitions.hex_58.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupAssocC
import Definitions.hex_c5.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormAlternating
import Theorems.hex_af.hex_d3.Thm_GlobalTheory_CompanionTheory_AltForm_cp_apply
import Theorems.hex_1a.hex_fc.Thm_GlobalTheory_CompanionTheory_AltForm_tm_congr
import Theorems.hex_35.hex_3f.Thm_GlobalTheory_CompanionTheory_GrpMain_Res_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedVariables false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AltForm
noncomputable section
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C]
variable {A : C ⥤ CommAlgCat.{0} R}
namespace GlobalTheory.CompanionTheory.AltForm
theorem _root_.solution (h : 1 + 1 = 2) (f g : Co A 1) (s : ComposableArrows C 2) :
    cp h f g s = tm s f (Fin.succAbove 2) (Fin.strictMono_succAbove 2).monotone *
      tm s g (Fin.succAbove 0) (Fin.strictMono_succAbove 0).monotone := by
  rw [cp_apply]
  congr 1
  · exact tm_congr s f _ _ (by funext i; fin_cases i <;> rfl)
  · exact tm_congr s g _ _ (by funext i; fin_cases i <;> rfl)
end GlobalTheory.CompanionTheory.AltForm
