-- Prove2me | solution 1 for GlobalTheory.T.arcTheorem_tools_of_wachModuleConclusions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T08:08:41.202366+00:00
-- url     : https://prove2.me/submissions/f6d8ad43-cef9-4624-87d4-18342768a66d

import Mathlib
import Definitions.hex_55.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ArcTheoremToolsOfWachModuleConclusions
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_7e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ArcTheoremToolsOfWachModuleConclusionsStatement
import Theorems.hex_36.hex_ad.Thm_GlobalTheory_ArcTools_arc_tools_from_clauses
import Theorems.hex_6e.hex_9c.Thm_GlobalTheory_Cyc_Cont_Bd_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F), UnusedSlot80.SaturationArcLifting D HW F ∧ UnusedSlot80.SaturationEtale D HW F ∧ ArcLiftingSetup.SaturationFrobeniusPullback D HW F ∧ UnusedSlot80.GammaPreservesUniformiser D HW F ∧ UnusedSlot80.KillerAtLevels D HW F ∧ UnusedSlot80.KillerBoundWithConstant D HW F 8 ∧ UnusedSlot80.KillerAtLevelsSecondForm D HW F ∧ UnusedSlot80.FirstFiltrationArcLifting D HW F ∧ UnusedSlot80.FirstFiltrationEtale D HW F ∧ UnusedSlot80.SecondFiltrationArcLifting D HW F ∧ UnusedSlot80.SecondFiltrationEtale D HW F ∧ UnusedSlot80.FiltrationPropertiesEtale D HW F Cm ∧ UnusedSlot80.H1fBaseChangeFree D := by
  first | exact @GlobalTheory.ArcTools.arc_tools_from_clauses | exact GlobalTheory.ArcTools.arc_tools_from_clauses | (intros; apply GlobalTheory.ArcTools.arc_tools_from_clauses <;> assumption)
end _root_.GlobalTheory.T
