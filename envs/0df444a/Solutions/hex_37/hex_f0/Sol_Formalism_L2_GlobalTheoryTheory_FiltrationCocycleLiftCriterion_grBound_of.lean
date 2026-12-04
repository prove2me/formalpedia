-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.FiltrationCocycleLiftCriterion.grBound_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:31:07.841464+00:00
-- url     : https://prove2.me/submissions/d33c5c87-3d50-4758-9c21-305104a4beb9

import Definitions.hex_ad.hex_83.Def_Formalism_LocalToGlobal_GlobalTheory_GL2_Statement
import Definitions.hex_d0.hex_5f.Def_Formalism_SharpRestriction_GlobalSchurBounds_FirstClaimLemmaTwoFourOfLemmaTwoThree
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_cb.hex_38.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_Principal
import Definitions.hex_7f.hex_a6.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_SplitK
import Definitions.hex_bc.hex_b5.Def_Formalism_UnipotentAdelicQuotients_ClassNumberQuad
import Definitions.hex_37.hex_c4.Def_Formalism_LocalToGlobal_GlobalTheory_GL2_TotallyComplexOfNoReal
import Theorems.hex_04.hex_87.Thm_Formalism_L2_GlobalTheoryTheory_FiltrationCocycleLiftCriterion_grCard_le_of_noReal
import Theorems.hex_1d.hex_3d.Thm_Formalism_L2_GlobalTheoryTheory_FiltrationCocycleLiftCriterion_totallyComplex_of_noReal
import Theorems.hex_41.hex_ae.Thm_Formalism_L2_GlobalTheoryTheory_FiltrationCocycleLiftCriterion_classNumber_le_four
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FiltrationCocycleLiftCriterion
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ShortIntervalPrimes NumberField
variable {K0 : Type} [Field K0] [NumberField K0]
variable (hCN : HeckeCharacterZeroLocus.ClassNumberQuad.ClassNumberLe.{0})
include hCN
namespace Formalism.L2.GlobalTheoryTheory.FiltrationCocycleLiftCriterion
theorem _root_.solution (hK : Module.finrank ℚ K0 = 2) (hE : IsEmpty (K0 →+* ℝ)) : GrBound K0 := by
  intro qq hqq
  obtain ⟨hle, hpos⟩ := grCard_le_of_noReal hE qq hqq
  refine ⟨hpos, ?_⟩
  have hh := classNumber_le_four hCN hK (totallyComplex_of_noReal hE)
  have h1 : (grCard K0 qq : ℝ) ≤ (classNumber K0 : ℝ) * (Ideal.absNorm qq : ℝ) := by
    unfold grCard
    exact_mod_cast hle
  unfold Bmod
  calc (grCard K0 qq : ℝ) ≤ (classNumber K0 : ℝ) * (Ideal.absNorm qq : ℝ) := h1
    _ ≤ 4 * |(discr K0 : ℝ)| * (Ideal.absNorm qq : ℝ) := by gcongr
end Formalism.L2.GlobalTheoryTheory.FiltrationCocycleLiftCriterion
