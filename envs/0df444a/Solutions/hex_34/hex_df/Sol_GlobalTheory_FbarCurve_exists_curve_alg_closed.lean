-- Prove2me | solution 1 for GlobalTheory.FbarCurve.exists_curve_alg_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T19:12:17.413409+00:00
-- url     : https://prove2.me/submissions/3c73029b-58a9-4ad6-957c-a71d0c631855

import Mathlib
import Definitions.hex_a4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntEmbCoe
import Definitions.hex_e3.hex_46.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FiniteDegreeMorphisms
import Definitions.hex_1f.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibOfSurjectivePullback
import Definitions.hex_54.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntersectionNumberFinitePushforward
import Definitions.hex_6a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOfRelativeDimensionOne
import Definitions.hex_b7.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartSmooth
import Definitions.hex_68.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyHomologyEquiv
import Definitions.hex_ed.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KawamataViehwegVanishingNumberFieldTwist
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_22.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceOfIsDomain
import Definitions.hex_27.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCurveOfDedekind
import Theorems.hex_e9.hex_df.Thm_GlobalTheory_FbarCurve_degLB_pull_comp
import Theorems.hex_22.hex_60.Thm_GlobalTheory_FbarCurve_exists_normal_finite
import Theorems.hex_d9.hex_d8.Thm_GlobalTheory_FbarCurve_exists_curve_of_dedekind
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_cb.hex_df.Thm_GlobalTheory_CurveRootGeometry_DegRel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_f4.hex_98.Thm_GlobalTheory_NefCurveTest_CurveTest_pull
import Theorems.hex_19.hex_85.Thm_GlobalTheory_NefDescent_fibre_point
import Theorems.hex_d3.hex_a9.Thm_GlobalTheory_ProjFin_interNumOn_eq_residueDegree_mul
import Theorems.hex_69.hex_66.Thm_GlobalTheory_ProperCurve_isProjOver_of_isProper
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FbarCurve
open TopologicalSpace GlobalTheory.CechPic
namespace GlobalTheory.FbarCurve
theorem _root_.solution (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [IsAlgClosed k] [CharP k p]
    (Y : Scheme.{0}) [IsIntegral Y] [Algebra (ZMod p) Γ(Y, ⊤)] (hd : topologicalKrullDim Y = 1)
    (hP : IsProper (strHom (ZMod p) Y)) :
    ∃ (C : Scheme.{0}) (_ : Algebra k Γ(C, ⊤)) (_ : IsIntegral C) (g : C ⟶ Y) (n d : ℕ), IsSmoothProjCurve k C ∧ 0 < n ∧
      0 < d ∧ ∀ L : LB Y, L.IsLB →
        (n : ℤ) * degLB k (L.pull g) = (d : ℤ) * interNum (ZMod p) (structureModule Y) ![L] := by
  obtain ⟨Yn, _, ν, hν, hη, hdn, hD⟩ := exists_normal_finite (ZMod p) Y hP hd
  letI : Algebra (ZMod p) Γ(Yn, ⊤) := algebraΓAlong (ZMod p) ν
  have hPn : IsProper (strHom (ZMod p) Yn) := by
    rw [← comp_strHom (k := ZMod p) (g := ν) (fun _ => rfl)]; infer_instance
  obtain ⟨C, _, _, g, n, hC, hn, hg⟩ := exists_curve_of_dedekind p k Yn hdn hPn hD
  have hdeg : 0 < ν.residueDegree (genericPoint Yn) := by
    obtain ⟨w, hw, hw'⟩ := NefDescent.fibre_point Yn Y ν (genericPoint Y) ⟨_, hη⟩
    have : w = genericPoint Yn :=
      (ν.isDiscrete_preimage_singleton (genericPoint Y)).eq_of_specializes (genericPoint_specializes w) hη hw |>.symm
    rwa [this] at hw'
  refine ⟨C, inferInstance, inferInstance, g ≫ ν, n, _, hC, hn, hdeg, fun L hL => ?_⟩
  rw [degLB_pull_comp g ν hL, hg _ (LB.isLB_pull hL ν), ← ProjFin.interNumOn_eq_residueDegree_mul (ZMod p) Y Yn ν
    (ProperCurve.isProjOver_of_isProper _ hd) hd hη L hL]
  exact ((interNumOn_eq_interNum_pull (fun _ => rfl) (isLB_vecOne hL)).trans
      (congrArg _ (funext fun j => by fin_cases j; rfl))).symm
end GlobalTheory.FbarCurve
