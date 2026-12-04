-- Prove2me | solution 1 for Formalism.MainNotions.G.first_theorem_tools_admitted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:04:37.749214+00:00
-- url     : https://prove2.me/submissions/277fcd45-a329-44e9-bc3f-12e2d925259d

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_4a.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities
import Definitions.hex_8a.hex_4f.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths
import Definitions.hex_b6.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Definitions.hex_18.hex_ed.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight
import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
import Definitions.hex_35.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CMFieldLemmas
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_93.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_ProofLW
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_ab.hex_63.Def_Development_AutomorphicArithmetic_OrbitLabellings_GalEArithFrobEqIotaHP
import Definitions.hex_49.hex_5e.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_SplitLow
import Definitions.hex_a4.hex_eb.Def_Lemmata_GeneralBFactUpperBis_Imports
import Definitions.hex_47.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCountTheoremWithConstants
import Theorems.hex_0f.hex_ea.Thm_Formalism_MainNotions_G_tool_statements_hold
import Theorems.hex_86.hex_82.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_b10
import Theorems.hex_d2.hex_a3.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_b11
import Theorems.hex_a5.hex_f1.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_b19
import Theorems.hex_46.hex_63.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_b9
import Theorems.hex_a6.hex_49.Thm_Formalism_MainNotions_G_Joints_degree_bounds_give_exponent_data
import Theorems.hex_f3.hex_4b.Thm_Formalism_MainNotions_G_Joints_integral_invariants_give_exponent_data
import Theorems.hex_f2.hex_dd.Thm_Formalism_MainNotions_G_Joints_invariant_denominator_gives_exponent_data


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.G
variable {D : D7} {L : SizeData₂ D}
open Formalism.BasicNotions
namespace Formalism.MainNotions.G
theorem _root_.solution (h70 : ExtremalProjectorTools) (h : Loc8All) (D : D7) : flipOneThree.AdmT D := by
  obtain ⟨⟨⟨_, hT12, hT13, _, hC15⟩, _, _, _, _⟩, ⟨hA1, hA3, _, _, _, _, _⟩, hA2⟩ := tool_statements_hold h70 D
  exact ⟨Joints.invariant_denominator_gives_exponent_data D hT12, Joints.integral_invariants_give_exponent_data D ⟨hT13, hC15⟩, h70.extremalProjectorAlt D,
    ⟨h.tKP1 D, h.tKP2 D, h.tKP3 D, h.tRES D⟩, Joints.degree_bounds_give_exponent_data D ⟨hA1, hA2, hA3⟩,
    ⟨ColumnFamilies.Top.b9 D, ColumnFamilies.Top.b10 D, ColumnFamilies.Top.b11 D, ColumnFamilies.Top.b19 D⟩, ⟨h.tCartanDomain, h.tCartanOnto⟩,
    ⟨h.lWitt, h.tFlatTop, h.tFlatHH⟩, ⟨h.hyperLatticeBasis, h.hyperDualInclusion, h.tBePerfect, h.tHLSpans⟩, h.tTestSide,
    h.tLPOneEvery, ⟨h.windowClauseThree D, h.lWeylV⟩⟩
end Formalism.MainNotions.G
