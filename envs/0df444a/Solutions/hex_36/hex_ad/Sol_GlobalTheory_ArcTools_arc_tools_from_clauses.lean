-- Prove2me | solution 1 for GlobalTheory.ArcTools.arc_tools_from_clauses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T08:06:44.142137+00:00
-- url     : https://prove2.me/submissions/5abceaff-f6ab-4934-961c-613ad99a3cf0

import Mathlib
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_7c.hex_12.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillerSecondTheoremHolds
import Definitions.hex_36.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationUnramifiedOfRingCondition
import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_5f.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorGeneralOfRingCondition
import Definitions.hex_d9.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorLevelsUnramifiedStatement
import Definitions.hex_7a.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachFrobeniusLatticeUnramifiedFunctor
import Definitions.hex_c8.hex_3e.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusIterateUniformizerUnitProducts
import Definitions.hex_9e.hex_b5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalizationQuotientSeparatedDvd
import Definitions.hex_21.hex_b4.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangeEveryTheory
import Definitions.hex_25.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_HerrClassFieldOfNorms
import Definitions.hex_3b.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeLaterClausesHoldStatement
import Definitions.hex_ef.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HerrPartAEveryRecord
import Definitions.hex_55.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ArcTheoremToolsOfWachModuleConclusions
import Theorems.hex_64.hex_2e.Thm_Formalism_MainNotions_HerrComplexNaturality_herr_naturality_theorem_holds
import Theorems.hex_68.hex_16.Thm_Formalism_MainNotions_UnusedSlot80_annihilator_levels_unramified_statement
import Theorems.hex_2a.hex_c9.Thm_Formalism_MainNotions_UnusedSlot80_base_change_statement
import Theorems.hex_33.hex_0a.Thm_Formalism_MainNotions_UnusedSlot80_cohomology_class_unramified_statement
import Theorems.hex_54.hex_40.Thm_Formalism_MainNotions_UnusedSlot80_firstFiltrationTheoremCaseA
import Theorems.hex_bd.hex_f2.Thm_Formalism_MainNotions_UnusedSlot80_firstFiltrationTheoremEtale
import Theorems.hex_5d.hex_c5.Thm_Formalism_MainNotions_UnusedSlot80_gamma_uniformizer_divisible_statement
import Theorems.hex_a3.hex_a7.Thm_Formalism_MainNotions_UnusedSlot80_killer_first_theorem_holds
import Theorems.hex_34.hex_48.Thm_Formalism_MainNotions_UnusedSlot80_killer_second_theorem_holds
import Theorems.hex_6a.hex_d7.Thm_Formalism_MainNotions_UnusedSlot80_saturation_general_statement
import Theorems.hex_eb.hex_60.Thm_Formalism_MainNotions_UnusedSlot80_saturation_pullback_statement
import Theorems.hex_be.hex_b7.Thm_Formalism_MainNotions_UnusedSlot80_saturation_unramified_statement
import Theorems.hex_4a.hex_a3.Thm_Formalism_MainNotions_UnusedSlot80_second_filtration_theorem_arc_lifting
import Theorems.hex_d5.hex_90.Thm_Formalism_MainNotions_UnusedSlot80_tools_unramified_statement
import Theorems.hex_30.hex_89.Thm_GlobalTheory_Cyc_FontW_Cpl_pi
import Theorems.hex_ec.hex_be.Thm_GlobalTheory_HerrFull_herr_part_a_every_record
import Theorems.hex_69.hex_68.Thm_GlobalTheory_T_wachLattice_laterClauses_hold


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.ArcTools
namespace GlobalTheory.ArcTools
theorem _root_.solution :
    ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F),
      UnusedSlot80.SaturationArcLifting D HW F ∧ UnusedSlot80.SaturationEtale D HW F ∧ ArcLiftingSetup.SaturationFrobeniusPullback D HW F ∧ UnusedSlot80.GammaPreservesUniformiser D HW F ∧
      UnusedSlot80.KillerAtLevels D HW F ∧ UnusedSlot80.KillerBoundWithConstant D HW F 8 ∧ UnusedSlot80.KillerAtLevelsSecondForm D HW F ∧
      UnusedSlot80.FirstFiltrationArcLifting D HW F ∧ UnusedSlot80.FirstFiltrationEtale D HW F ∧ UnusedSlot80.SecondFiltrationArcLifting D HW F ∧ UnusedSlot80.SecondFiltrationEtale D HW F ∧
      UnusedSlot80.FiltrationPropertiesEtale D HW F Cm ∧ UnusedSlot80.H1fBaseChangeFree D := by
  intro D HW F Cm
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, c2, a, b, c, d, l3, pE⟩ := GlobalTheory.T.wachLattice_laterClauses_hold D HW F Cm
  have hNat : HerrComplexNaturality.HerrNaturality D HW F :=
    HerrComplexNaturality.herr_naturality_theorem_holds D HW F (GlobalTheory.HerrFull.herr_part_a_every_record D HW F)
  have sA : UnusedSlot80.SaturationArcLifting D HW F := UnusedSlot80.saturation_general_statement D HW F ⟨p1, p9⟩
  have sE : UnusedSlot80.SaturationEtale D HW F := UnusedSlot80.saturation_unramified_statement D HW F ⟨p1, p9⟩
  have sP : ArcLiftingSetup.SaturationFrobeniusPullback D HW F := UnusedSlot80.saturation_pullback_statement D HW F p9
  have pi : UnusedSlot80.GammaPreservesUniformiser D HW F := UnusedSlot80.gamma_uniformizer_divisible_statement D HW F p9
  have kL : UnusedSlot80.KillerAtLevels D HW F := UnusedSlot80.annihilator_levels_unramified_statement D HW F Cm ⟨p4, p9⟩
  have kA : UnusedSlot80.KillerBoundWithConstant D HW F 8 := UnusedSlot80.killer_first_theorem_holds D HW F (le_refl _) ⟨kL, pi⟩
  have kE : UnusedSlot80.KillerAtLevelsSecondForm D HW F := UnusedSlot80.killer_second_theorem_holds D HW F pi
  have f1A : UnusedSlot80.FirstFiltrationArcLifting D HW F := UnusedSlot80.firstFiltrationTheoremCaseA D HW F ⟨p2, p5, p9, a, hNat⟩
  have f1E : UnusedSlot80.FirstFiltrationEtale D HW F := UnusedSlot80.firstFiltrationTheoremEtale D HW F ⟨p2, p5, p9, a, hNat⟩
  have f2A : UnusedSlot80.SecondFiltrationArcLifting D HW F := UnusedSlot80.second_filtration_theorem_arc_lifting D HW F ⟨⟨p7, p9, b⟩, f1A⟩
  have f2E : UnusedSlot80.SecondFiltrationEtale D HW F := UnusedSlot80.cohomology_class_unramified_statement D HW F ⟨⟨p7, p9, b⟩, f1E⟩
  have tE : UnusedSlot80.FiltrationPropertiesEtale D HW F Cm := UnusedSlot80.tools_unramified_statement D HW F Cm ⟨p3, p4, p9⟩
  have bc : UnusedSlot80.H1fBaseChangeFree D := UnusedSlot80.base_change_statement D
  exact ⟨sA, sE, sP, pi, kL, kA, kE, f1A, f1E, f2A, f2E, tE, bc⟩
end GlobalTheory.ArcTools
