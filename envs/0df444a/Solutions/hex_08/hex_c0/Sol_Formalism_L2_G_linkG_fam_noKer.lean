-- Prove2me | solution 1 for Formalism.L2.G.linkG_fam_noKer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-15T23:10:34.510872+00:00
-- url     : https://prove2.me/submissions/14e86dd6-8d04-4551-969a-aa5b44e530b1

import Definitions.hex_47.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCountTheoremWithConstants
import Definitions.hex_00.hex_53.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums
import Definitions.hex_17.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_InitialMinorTransposeMemHighestWeight
import Definitions.hex_4a.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities
import Definitions.hex_f7.hex_6f.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree
import Definitions.hex_88.hex_91.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_DualInclusionLattices
import Definitions.hex_6d.hex_39.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_LoBlockActComp
import Definitions.hex_7a.hex_34.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_MulMemRiemannRochSpaceAdd
import Definitions.hex_0d.hex_22.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_WeylDim
import Definitions.hex_78.hex_ff.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_Cartan
import Definitions.hex_08.hex_76.Def_Formalism_SharpRestriction_GrowthBounds_JointsLit
import Definitions.hex_c0.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_SizesAtRecord
import Definitions.hex_ee.hex_d4.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PrvAndKernelCommutationUpToUnitsOfRests
import Definitions.hex_f5.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_LPBase
import Definitions.hex_69.hex_e5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_OperatorsPreserveLattices
import Definitions.hex_5f.hex_7b.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_Sandwich
import Definitions.hex_7d.hex_52.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_LetterWtAnti
import Definitions.hex_01.hex_61.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSideFinal
import Definitions.hex_da.hex_79.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PositivityConditionHolds
import Definitions.hex_20.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_NpDescFOfValRatF
import Definitions.hex_3c.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains
import Definitions.hex_65.hex_37.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_OrbitSumStabilizer
import Definitions.hex_ad.hex_1e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_StmtNumFEx
import Definitions.hex_10.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow
import Definitions.hex_64.hex_de.Def_Formalism_SharpRestriction_GrowthBounds_WittIdentPI
import Definitions.hex_f3.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor
import Definitions.hex_d9.hex_d5.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials
import Definitions.hex_bb.hex_39.Def_Formalism_SharpRestriction_GrowthBounds_AevalValuation
import Definitions.hex_9b.hex_6f.Def_Formalism_LocalToGlobal_GroupLattices_AdmissibleFamilyNoKernel
import Theorems.hex_e1.hex_5b.Thm_Formalism_L2_G_hypIAt_ev
import Theorems.hex_7d.hex_ca.Thm_Formalism_L2_G_linkG_without_kernels
import Theorems.hex_aa.hex_62.Thm_Formalism_L2_G_Model_lpBaseChange
import Theorems.hex_0a.hex_b6.Thm_Formalism_L2_G_Model_modelSandwichG_of_ties
import Theorems.hex_b2.hex_1e.Thm_Formalism_L2_G_Model_operators_preserve_lattices
import Theorems.hex_65.hex_5e.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_La_nonneg
import Theorems.hex_0d.hex_d8.Thm_Formalism_MainNotions_AuxBlock8_Pf_La_nonneg
import Theorems.hex_92.hex_42.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_La_nonneg
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_30.hex_f2.Thm_Formalism_MainNotions_ColumnSystems_Pf_TransportedAlt_and
import Theorems.hex_29.hex_7e.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_a2
import Theorems.hex_9a.hex_14.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_b1
import Theorems.hex_17.hex_53.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_b2
import Theorems.hex_a8.hex_7f.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_b3
import Theorems.hex_0b.hex_9f.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_b4
import Theorems.hex_70.hex_75.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_b5
import Theorems.hex_2b.hex_34.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_b6
import Theorems.hex_84.hex_c6.Thm_Formalism_MainNotions_G_Ev_and
import Theorems.hex_78.hex_9f.Thm_Formalism_MainNotions_G_Joints_expBound_of
import Theorems.hex_aa.hex_eb.Thm_Formalism_MainNotions_G_Joints_hypIIAt_fam
import Theorems.hex_c9.hex_76.Thm_Formalism_MainNotions_G_Joints_linear_programming_input_of_hypotheses
import Theorems.hex_37.hex_c4.Thm_Formalism_MainNotions_G_Joints_weylSandwich_of_model
import Theorems.hex_e1.hex_f5.Thm_Formalism_MainNotions_G_Joints_weyl_sandwich_of_factors
import Theorems.hex_51.hex_19.Thm_Formalism_MainNotions_G_La_nonneg
import Theorems.hex_b7.hex_12.Thm_Formalism_MainNotions_G_TopChoiceBounds_family_band_ratio_holds
import Theorems.hex_91.hex_7e.Thm_Formalism_MainNotions_G_TopChoiceBounds_family_order_bound_holds
import Theorems.hex_f6.hex_bb.Thm_Formalism_MainNotions_G_TopChoiceBounds_sandwich_of_exponent_clause
import Theorems.hex_30.hex_3d.Thm_Formalism_MainNotions_G_family_first_bound_of_theorem
import Theorems.hex_cb.hex_7a.Thm_Formalism_MainNotions_G_family_first_lemma
import Theorems.hex_bd.hex_ea.Thm_Formalism_MainNotions_G_family_kappa_bound
import Theorems.hex_b5.hex_19.Thm_Formalism_MainNotions_G_family_orders_bound_of_lemma
import Theorems.hex_e4.hex_a0.Thm_Formalism_MainNotions_G_family_orders_first_part
import Theorems.hex_59.hex_f0.Thm_Formalism_MainNotions_G_family_second_bound_of_theorem
import Theorems.hex_be.hex_b9.Thm_Formalism_MainNotions_G_family_sizes_bound
import Theorems.hex_d6.hex_da.Thm_Formalism_MainNotions_G_kapIDefF
import Theorems.hex_0f.hex_57.Thm_Formalism_MainNotions_G_rho_le_rhoB
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_8c.hex_35.Thm_Formalism_MainNotions_UnusedSlot33_field_lemmas_except_seven
import Theorems.hex_3a.hex_94.Thm_Formalism_MainNotions_flipOneThree_Pf_TransportedAlt_and


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.L2.G
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (h14 : SecondTheoremAtFamily Fm) (h13 : FirstTheoremAtFamily Fm)
    (hLa : 0 < Fm.GK.La) (hCe : 1 ≤ Fm.cX.Ce) (hCb : Ev Fm fun x i => CbLarge Fm.GK (Fm.L x i).sc)
    (hE : Ev Fm fun x i => TrivialStabiliserFiniteClasses (Fm.D x i)) (hS : Ev Fm fun x i => Joints.StdSubAt (Fm.D x i))
    (h2 : Adm2F Fm) (hd : NPDescF Fm) (hCN : CornerGLContinuity.FamilyWindowLogBound Fm) : LinkG Fm := by
  obtain ⟨C, hC0, a1, a2, a3, a4, a5, a6, hp14⟩ := h14
  obtain ⟨CH, C', b0, b1, b2, b3, b4, b5, b6, hp13⟩ := h13
  have h6 := family_second_bound_of_theorem Fm C hC0 a1 a2 a3 a4 a5 a6 hp14
  have h7 := family_kappa_bound Fm (kapIDefF Fm)
  have h8 := family_first_bound_of_theorem Fm CH C' (kapIDefF Fm) b0 b1 b2 b3 b4 b5 b6 hp13
  have hCe0 : 0 ≤ Fm.cX.Ce := le_trans zero_le_one hCe
  obtain ⟨C₅, h59⟩ := UnusedSlot33.field_lemmas_except_seven
  have hO : CornerGLContinuity.FamilyGlobalOrderEstimate Fm 100 := fun x i => (h59 (Fm.D x i) (Fm.L x i).sc).2.2.2.1
  have h9 : Adm9F Fm := by
    obtain ⟨x1, hx1⟩ := Ev.x1 Fm
    exact ⟨Fm.cX.Ce, hCe0, x1, fun x hx i => Joints.weyl_sandwich_of_factors _ _ _ Fm.cX.Ce hCe0 (Fm.ex x (hx1 x hx i) i).ep_def
      (Joints.weylSandwich_of_model _ (Model.modelSandwichG_of_ties _ (Fm.gatT x i)))
      (Joints.expBound_of _ _ _ Fm.cX.Ce hCe (Fm.ex x (hx1 x hx i) i).ep_def (Fm.params x (hx1 x hx i) i)
        (Fm.gatT x i))⟩
  have hLP : Ev Fm fun x i => CornerGLContinuity.OrbitLatticeBounds (Fm.D x i) (Fm.L x i) (Fm.Gx x i) (Fm.Gy x i) Fm.GK := by
    obtain ⟨x0, h⟩ := ((((h6.and h7).and hS).and (hypIAt_ev Fm hLa hCN)).and
      (Joints.hypIIAt_fam Fm hCN)).and hCb
    exact ⟨x0, fun x hx i => Joints.linear_programming_input_of_hypotheses _ _ _ _ _ (h x hx i).1.1.1.1.1 (h x hx i).1.1.1.1.2
        (h x hx i).1.1.1.2 Model.lpBaseChange (h x hx i).1.1.2 (h x hx i).1.2
        (rho_le_rhoB _ _ _ Fm.GK_nonneg.2.1 (La_nonneg Fm.GK_nonneg.1 _) (h x hx i).2)⟩
  have hEp : Ev Fm fun x i => CornerGLContinuity.LatticeSandwich (Fm.D x i) (Fm.L x i) (Fm.Gx x i) := by
    obtain ⟨Ce, _, x0, h⟩ := id h9
    exact ⟨x0, fun x hx i => TopChoiceBounds.sandwich_of_exponent_clause _ Ce (Fm.gatT x i) (h x hx i)⟩
  exact linkG_without_kernels Fm (family_first_lemma Fm) h2 (family_orders_first_part Fm 100 (TopChoiceBounds.family_order_bound_holds Fm 100) hO)
    (family_orders_bound_of_lemma Fm (TopChoiceBounds.family_band_ratio_holds Fm) hCN) (family_sizes_bound Fm hLa) h6 h7 h8 h9 hE
    ⟨0, fun x _ i u w hg => Model.operators_preserve_lattices _ _⟩ hLP hEp hd
end Formalism.L2.G
