-- Prove2me | solution 1 for Formalism.MainNotions.ZetaZeroFreeRegion.admissible_family_iff_components
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T12:08:01.958269+00:00
-- url     : https://prove2.me/submissions/927723ff-5761-4765-a212-d9fab90a5c83

import Definitions.hex_13.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_ZetaZeroFreeRegion
import Definitions.hex_c1.hex_b5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_ZetaZeroFreeRegion
import Definitions.hex_35.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CMFieldLemmas
import Definitions.hex_be.hex_ca.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_83.hex_fc.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_LipschitzWeightAndMinimum
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_83.hex_4f.Def_Development_AutomorphicArithmetic_ConductorsKronecker_dataField
import Definitions.hex_d8.hex_ae.Def_Development_AutomorphicArithmetic_ConductorsKronecker_Imports
import Definitions.hex_a0.hex_41.Def_Development_AutomorphicArithmetic_ConductorsKronecker_kronecker
import Definitions.hex_d8.hex_0b.Def_Development_AutomorphicArithmetic_ConductorsKronecker_RecSurj
import Definitions.hex_ee.hex_30.Def_Development_AutomorphicArithmetic_ConductorsKronecker_InertiaD
import Definitions.hex_c9.hex_1d.Def_Development_AutomorphicArithmetic_ConductorsKronecker_ChCond
import Definitions.hex_e5.hex_5a.Def_Development_AutomorphicArithmetic_ConductorsKronecker_IsInertIff
import Definitions.hex_88.hex_cb.Def_Development_AutomorphicArithmetic_PrimitiveCosets_hostFactsS
import Definitions.hex_66.hex_ea.Def_Development_AutomorphicArithmetic_DedekindLFunctions_LandauTheorems_ChBalance
import Definitions.hex_c7.hex_8a.Def_Development_AutomorphicArithmetic_ConductorsKronecker_CostPropositionBasicBound
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_66.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_RamificationTwoAndConjugationAtQAndD
import Theorems.hex_aa.hex_38.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_chebyshev_bounds_one_fifth
import Theorems.hex_22.hex_98.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_second_admissible_holds
import Theorems.hex_4d.hex_6a.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_content_divisibility_clause
import Theorems.hex_66.hex_96.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_primitive_reading_holds
import Theorems.hex_3c.hex_bd.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_subgroup_admissible_holds
import Theorems.hex_63.hex_80.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_zero_window_bound_holds
import Theorems.hex_bf.hex_0e.Thm_P2M_UpperTheory_Comparison__hostFactsS_fb5313d5199c
import Theorems.hex_07.hex_42.Thm_UpperTheory_GL_dataField
import Theorems.hex_ca.hex_80.Thm_UpperTheory_GL_kronecker


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ZetaZeroFreeRegion
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.MainNotions Formalism.LFunctionChainParameters
namespace Formalism.MainNotions.ZetaZeroFreeRegion
theorem _root_.solution (Fm : DFamP) (ε0 : ℝ) :
    AdmFe Fm ε0 ↔ FamilyLemmaTwoOne Fm ε0 ∧ FamilyPropTwoSix Fm ε0 ∧ FamilyCharacterSumBounds Fm ε0 ∧ FamilyTopBoundAbsolute Fm ε0 ∧ adm8 := by
  have all : ∀ P : D7 → Prop, (∀ D, P D) → AllLarge Fm ε0 (fun D _ => P D) :=
    fun P hP _ _ _ _ => ⟨2, by norm_num, fun _ _ _ => hP _⟩
  constructor
  · rintro ⟨-, -, -, h4, h5, h6, h7, h8, -⟩
    exact ⟨h4, h5, h6, h7, h8⟩
  · rintro ⟨h4, h5, h6, h7, h8⟩
    exact ⟨all _ chebyshev_bounds_one_fifth, all _ second_admissible_holds, all _ subgroup_admissible_holds, h4, h5, h6, h7, h8, content_divisibility_clause,
      all _ primitive_reading_holds, all _ zero_window_bound_holds⟩
end Formalism.MainNotions.ZetaZeroFreeRegion
