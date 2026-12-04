-- Prove2me | solution 1 for Formalism.MainNotions.G.split_theorem_with_constants
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:04:53.052806+00:00
-- url     : https://prove2.me/submissions/034fc95b-fdf8-4509-a71d-048867d28379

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
import Theorems.hex_8d.hex_53.Thm_Formalism_MainNotions_G_CountingStatementReduction_weight_condition_from_integral_form
import Theorems.hex_73.hex_e2.Thm_Formalism_MainNotions_G_GLWeightTheory_weight_condition_from_integral_form
import Theorems.hex_7c.hex_43.Thm_Formalism_MainNotions_G_Joints_derivation_of_lattice_index
import Theorems.hex_19.hex_a9.Thm_Formalism_MainNotions_G_Joints_digit_identity_of_decomposition
import Theorems.hex_5f.hex_95.Thm_Formalism_MainNotions_G_Joints_isotypic_coefficient_of_degree_bound
import Theorems.hex_ba.hex_44.Thm_Formalism_MainNotions_G_Joints_isotypic_multiplicity_of_reducibility
import Theorems.hex_db.hex_bb.Thm_Formalism_MainNotions_G_Joints_polIsoDecompB_of
import Theorems.hex_d8.hex_6a.Thm_Formalism_MainNotions_G_Joints_projection_of_isotypic_decomposition
import Theorems.hex_28.hex_0e.Thm_Formalism_MainNotions_G_Joints_span_column_clauses
import Theorems.hex_af.hex_72.Thm_Formalism_MainNotions_G_Joints_third_degree_bound_gives_span_clause
import Theorems.hex_18.hex_69.Thm_Formalism_MainNotions_G_Joints_twisted_valuation_second_sentence
import Theorems.hex_01.hex_04.Thm_Formalism_MainNotions_G_Joints_valuation_clauses_of_lattice_index
import Theorems.hex_89.hex_2f.Thm_Formalism_MainNotions_PlaneGram_stmtE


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
theorem _root_.solution (h70 : ExtremalProjectorTools) (h : Loc6) (D : D7) :
    ∃ FormalChartAtZero CE C6 C18 : ℝ, 0 < FormalChartAtZero ∧ 0 < CE ∧ 0 < C6 ∧ 0 < C18 ∧ ∀ CH : ℝ, FormalChartAtZero ≤ CH → PlaneGramData.aux₃ D CH CE C6 C18 := by
  obtain ⟨⟨⟨_, _, _, _, hC15⟩, hV, _, ⟨_, hL52⟩, hL61⟩, ⟨_, hA3, _, _, _, _, _⟩, hA2⟩ := tool_statements_hold h70 D
  obtain ⟨FormalChartAtZero, CE, C6, C18, h0, h1, h2, h3, hS⟩ := (Formalism.MainNotions.PlaneGram.stmtE D)
  refine ⟨FormalChartAtZero, CE, C6, C18, h0, h1, h2, h3, fun CH hCH p O _ _ _ _ hSet => hS CH hCH p O hSet ?_⟩
  exact ⟨Joints.isotypic_multiplicity_of_reducibility D hV (Joints.polIsoDecompB_of D (GLWeightTheory.weight_condition_from_integral_form D)) p O hSet,
    ⟨Joints.valuation_clauses_of_lattice_index D hL61.1 p O hSet, Joints.twisted_valuation_second_sentence D p O hSet⟩,
    ⟨Joints.isotypic_coefficient_of_degree_bound D hA2 p O hSet, Joints.third_degree_bound_gives_span_clause D hA3 p O hSet, Joints.span_column_clauses D p O hSet⟩,
    Joints.projection_of_isotypic_decomposition D hC15 hV.2 (Joints.polIsoDecompB_of D (GLWeightTheory.weight_condition_from_integral_form D)) p O hSet, Joints.digit_identity_of_decomposition D hL52.1 p O hSet,
    Joints.derivation_of_lattice_index D hL61.2.1 p O hSet⟩
end Formalism.MainNotions.G
