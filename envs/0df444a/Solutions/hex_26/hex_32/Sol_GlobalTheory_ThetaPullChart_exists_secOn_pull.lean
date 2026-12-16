-- Prove2me | solution 1 for GlobalTheory.ThetaPullChart.exists_secOn_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T19:32:39.080498+00:00
-- url     : https://prove2.me/submissions/7a29fa56-7778-4a45-a2ed-c1fa4dfac253

import Mathlib
import Definitions.hex_20.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsChartOf
import Definitions.hex_13.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationBaseChangeModels
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_b9.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSecOnPowerOfLocalBases
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_30.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSectionsOnOpenPull
import Theorems.hex_fc.hex_b2.Thm_GlobalTheory_ThetaPullChart_gs_piece
import Theorems.hex_a8.hex_ae.Thm_GlobalTheory_ThetaPullChart_gs_secOn
import Theorems.hex_21.hex_32.Thm_GlobalTheory_ThetaPullChart_units_mul_inv_cancel_left
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d2.hex_4a.Thm_GlobalTheory_AbLocusPull_gs_secOn
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_d5.hex_48.Thm_GlobalTheory_AnalyticHom_val_mul
import Theorems.hex_12.hex_72.Thm_GlobalTheory_ArtinKernel_exists_chart
import Theorems.hex_55.hex_b8.Thm_GlobalTheory_DenseFibreIso_exists_chart
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_d1.hex_57.Thm_GlobalTheory_HolSecAlg_exists_chart
import Theorems.hex_df.hex_15.Thm_GlobalTheory_KS_InvHom_inv_one
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_ac.hex_ec.Thm_GlobalTheory_LBGerm_gs_secOn
import Theorems.hex_4d.hex_99.Thm_GlobalTheory_LocalLift_exists_chart
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_6b.hex_d0.Thm_GlobalTheory_MatchCoord_MeetsOpens_fn_ext
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_4b.hex_11.Thm_GlobalTheory_PowUnif_exists_chart
import Theorems.hex_df.hex_85.Thm_GlobalTheory_PullHermitian_exists_chart
import Theorems.hex_d5.hex_97.Thm_GlobalTheory_PullIso_val_mul
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_e7.hex_d1.Thm_GlobalTheory_RootConst_exists_chart
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_6f.hex_4b.Thm_GlobalTheory_SS_WeakNeronEx_exists_chart
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_3b.hex_c4.Thm_GlobalTheory_SelfCube_exists_chart
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_2e.hex_b8.Thm_GlobalTheory_SymmetricSemicharacter_exists_chart
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_66.hex_9e.Thm_GlobalTheory_ThetaModelGroup_exists_chart
import Theorems.hex_06.hex_3c.Thm_GlobalTheory_ThetaUnit_gs_secOn
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_93.hex_60.Thm_GlobalTheory_TorusNil_exists_chart
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_67.hex_72.Thm_GlobalTheory_WeilExp_val_mul
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_60.hex_09.Thm_GlobalTheory_ZH_ToImm_exists_chart
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d5.hex_ec.Thm_GlobalTheory_ZH_exists_secOn_glue
import Theorems.hex_14.hex_87.Thm_GlobalTheory_ZM_CoordChart_exists_chart
import Theorems.hex_64.hex_c0.Thm_GlobalTheory_ZM_LocalCoord_exists_chart
import Theorems.hex_bb.hex_20.Thm_GlobalTheory_ZM_OpenFamily_exists_chart
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_a3.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_self
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_b9.hex_fe.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_ext
import Theorems.hex_f6.hex_32.Thm_ReciprocityTheory_L2DbarEstimates_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.Reg GlobalTheory.FlagMod
noncomputable section
open GlobalTheory GlobalTheory.ThetaPullChart
variable {X X' : Scheme.{0}}
namespace GlobalTheory.ThetaPullChart
theorem _root_.solution {L : LB X} {L' : LB X'} (hL : L.IsLB) (hL' : L'.IsLB) {F : X' ⟶ X}
    (w : LB.Iso L' (L.pull F)) (hw : w.IsGen) {V : X.Opens} {V' : X'.Opens} (hV : V' ≤ F ⁻¹ᵁ V)
    {θ : ∀ i, Γ(X, V ⊓ L.U i)} (hθ : θ ∈ secOn L V) :
    ∃ θ' ∈ secOn L' V', ∀ (x : X') (a : L.ι) (i' : L'.ι), x ∈ V' → x ∈ L'.U i' → F x ∈ L.U a →
      gs (𝟙 X') x (V' ⊓ L'.U i') (θ' i') = gs F x (V ⊓ L.U a) (θ a) * ((gw w (𝟙 X') x a i')⁻¹).val := by
  have hP := (isGen_iff w).1 hw
  let T : L.ι → X'.Opens := fun a => V' ⊓ F ⁻¹ᵁ L.U a
  have h1 : ∀ a i', T a ⊓ L'.U i' ≤ F ⁻¹ᵁ (V ⊓ L.U a) := fun a i' x hx => ⟨hV hx.1.1, hx.1.2⟩
  have h2 : ∀ a i', T a ⊓ L'.U i' ≤ (L.pull F).U (fun _ => a) ⊓ L'.U i' :=
    fun a i' x hx => ⟨mem_pull.2 hx.1.2, hx.2⟩
  let σ : ∀ a i', Γ(X', T a ⊓ L'.U i') := fun a i' =>
    resG X' (h1 a i') ((F.app (V ⊓ L.U a)).hom (θ a)) * resG X' (h2 a i') ((w.s (fun _ => a, i'))⁻¹).val
  have hσg : ∀ a i' x (hx : x ∈ T a ⊓ L'.U i'),
      gs (𝟙 X') x _ (σ a i') = gs F x _ (θ a) * ((gw w (𝟙 X') x a i')⁻¹).val :=
    fun a i' x hx => gs_piece w (θ a) a i' (h1 a i') (h2 a i') x hx
  have hσ : ∀ a, σ a ∈ secOn L' (T a) := by
    intro a
    refine fun i' j' => fn_ext fun x hx => ?_
    have hxi : x ∈ T a ⊓ L'.U i' := hx.1
    have hxj : x ∈ T a ⊓ L'.U j' := ⟨hx.1.1, hx.2⟩
    unfold resG
    rw [gs_res (𝟙 X') x _ hx, hσg a i' x hxi, gs_mul (𝟙 X') x _ hx, gs_res (𝟙 X') x _ hx,
      gs_res (𝟙 X') x _ hx, hσg a j' x hxj, gs_unit (𝟙 X') x (L'.U i' ⊓ L'.U j') ⟨hx.1.2, hx.2⟩]
    have ha : (𝟙 X' ≫ F) x ∈ L.U a := hx.1.1.2
    have e := hP X' (𝟙 X') x a a i' j' ha ha hx.1.2 hx.2
    rw [gm_self hL _ x ha, one_mul] at e
    rw [e, mul_inv_rev, inv_inv, Units.val_mul]
    ring
  have hc : ∀ a b i', resG X' (inf_le_inf_right _ inf_le_left : (T a ⊓ T b) ⊓ L'.U i' ≤ T a ⊓ L'.U i') (σ a i') =
      resG X' (inf_le_inf_right _ inf_le_right : (T a ⊓ T b) ⊓ L'.U i' ≤ T b ⊓ L'.U i') (σ b i') := by
    intro a b i'
    refine fn_ext fun x hx => ?_
    unfold resG
    have hxa : x ∈ T a ⊓ L'.U i' := ⟨hx.1.1, hx.2⟩
    have hxb : x ∈ T b ⊓ L'.U i' := ⟨hx.1.2, hx.2⟩
    rw [gs_res (𝟙 X') x _ hx, gs_res (𝟙 X') x _ hx, hσg a i' x hxa, hσg b i' x hxb]
    have ha : (𝟙 X' ≫ F) x ∈ L.U a := hx.1.1.2
    have hb : (𝟙 X' ≫ F) x ∈ L.U b := hx.1.2.2
    have e := hP X' (𝟙 X') x a b i' i' ha hb hx.2 hx.2
    rw [gm_self hL' (𝟙 X') x hx.2, inv_one, mul_one, Category.id_comp] at e
    have eθ := gs_secOn hθ F x a b ⟨⟨hV hx.1.1.1, ha⟩, hb⟩
    rw [e, eθ]
    exact units_mul_inv_cancel_left _ _ _
  obtain ⟨τ, hτ, hτσ⟩ := GlobalTheory.ZH.exists_secOn_glue L' V' T (fun a => inf_le_left)
    (fun x hx => by obtain ⟨a, ha⟩ := exists_chart hL (F x); exact ⟨a, hx, ha⟩) σ hσ hc
  refine ⟨τ, hτ, fun x a i' hx hi' ha => ?_⟩
  have hxa : x ∈ T a ⊓ L'.U i' := ⟨⟨hx, ha⟩, hi'⟩
  rw [← hσg a i' x hxa, ← hτσ a i']
  unfold resG
  exact (gs_res (𝟙 X') x _ hxa _).symm
end GlobalTheory.ThetaPullChart
