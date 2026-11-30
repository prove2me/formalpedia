-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.KP.sum_piFinset_cons
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:42:51.236791+00:00
-- url     : https://prove2.me/submissions/a0318d19-5ba0-4e56-b94f-c1877196fe79

import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_bb.hex_4c.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DescendingProdEqFactorialChoose
import Definitions.hex_e0.hex_fe.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExponentFactorialAddSingleOne
import Definitions.hex_40.hex_35.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectorLatticeScaling
import Definitions.hex_a4.hex_57.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationNonnegIffIntegral
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_12.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightConditionFromIntegralForm
import Definitions.hex_2b.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PolynomialMemWeightSpaceIff
import Definitions.hex_47.hex_ba.Def_Formalism_GrowthSums_FactorialBaseGrowth_Coarse
import Definitions.hex_14.hex_ae.Def_Formalism_GrowthSums_FactorialBaseGrowth_Harmonic
import Definitions.hex_7a.hex_64.Def_Formalism_GrowthSums_FactorialBaseGrowth_LogCoef
import Definitions.hex_d0.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MahPadicGeOfDvd
import Definitions.hex_0e.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_BinomialExpansionCoeffZeroOfDeg
import Definitions.hex_1a.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MemBoundedDegreeExponentsIff
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_e7.hex_c7.Def_Lemmata_MiscLemmasE_Imports
import Definitions.hex_17.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_InitialMinorTransposeMemHighestWeight
import Theorems.hex_62.hex_35.Thm_Bl_ClearingDenominators_goal1
import Theorems.hex_88.hex_03.Thm_Bl_FirstBlockLemmaE_goal1
import Theorems.hex_cc.hex_27.Thm_Bl_SecondBlockLemmaF_goal1
import Theorems.hex_ed.hex_5d.Thm_Bl_general_b_fact_left_alt_form_goal1
import Theorems.hex_01.hex_b7.Thm_Bl_general_b_fact_left_bis_form_goal1
import Theorems.hex_1b.hex_28.Thm_Bl_general_b_fact_left_version_goal1
import Theorems.hex_56.hex_23.Thm_Bl_general_b_fact_right_ter_form_goal1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.KP
open Formalism.GradedWeylDivisibility
namespace Formalism.MainNotions.G.Joints.KP
theorem _root_.solution {M : Type*} [AddCommMonoid M] (r : ℕ) (S : Fin (r + 1) → Finset ℕ)
    (F : (Fin (r + 1) → ℕ) → M) :
    ∑ μ ∈ Fintype.piFinset S, F μ =
      ∑ a ∈ S 0, ∑ μ' ∈ Fintype.piFinset (fun t : Fin r => S t.succ), F (Fin.cons a μ') := by
  first | exact Bl.SecondBlockLemmaF.goal1 .. | (apply Bl.SecondBlockLemmaF.goal1 <;> assumption) | (intros; apply Bl.SecondBlockLemmaF.goal1 <;> assumption) | (apply @Bl.SecondBlockLemmaF.goal1 <;> assumption) | (intros; apply @Bl.SecondBlockLemmaF.goal1 <;> assumption) | (apply @Bl.SecondBlockLemmaF.goal1 <;> first | assumption | infer_instance)
end Formalism.MainNotions.G.Joints.KP
