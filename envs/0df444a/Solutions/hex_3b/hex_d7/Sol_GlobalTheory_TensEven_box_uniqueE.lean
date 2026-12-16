-- Prove2me | solution 1 for GlobalTheory.TensEven.box_uniqueE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:36:39.211618+00:00
-- url     : https://prove2.me/submissions/2a9ee3b8-495b-485d-b46d-8bbfbb0a9904

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_65.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValEqOfAppInjective
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_30.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorDataPsiIsEven
import Theorems.hex_9e.hex_71.Thm_GlobalTheory_TensEven_ratioE_trans
import Theorems.hex_8e.hex_4a.Thm_GlobalTheory_TensEven_exists_ratioE
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_8b.hex_dc.Thm_GlobalTheory_AnalyticHom_val_one
import Theorems.hex_12.hex_72.Thm_GlobalTheory_ArtinKernel_exists_chart
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_55.hex_b8.Thm_GlobalTheory_DenseFibreIso_exists_chart
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_d1.hex_57.Thm_GlobalTheory_HolSecAlg_exists_chart
import Theorems.hex_35.hex_94.Thm_GlobalTheory_IsRatioFamily_gs_eq
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_4d.hex_99.Thm_GlobalTheory_LocalLift_exists_chart
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_6b.hex_d0.Thm_GlobalTheory_MatchCoord_MeetsOpens_fn_ext
import Theorems.hex_4b.hex_11.Thm_GlobalTheory_PowUnif_exists_chart
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_df.hex_85.Thm_GlobalTheory_PullHermitian_exists_chart
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_e7.hex_d1.Thm_GlobalTheory_RootConst_exists_chart
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_3f.hex_d5.Thm_GlobalTheory_SS_StalkDer_gm_res
import Theorems.hex_6f.hex_4b.Thm_GlobalTheory_SS_WeakNeronEx_exists_chart
import Theorems.hex_cc.hex_76.Thm_GlobalTheory_SecGlue_Rel_gs_eq
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_3b.hex_c4.Thm_GlobalTheory_SelfCube_exists_chart
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_2e.hex_b8.Thm_GlobalTheory_SymmetricSemicharacter_exists_chart
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_66.hex_9e.Thm_GlobalTheory_ThetaModelGroup_exists_chart
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_93.hex_60.Thm_GlobalTheory_TorusNil_exists_chart
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_ZH_RatModel_val_one
import Theorems.hex_60.hex_09.Thm_GlobalTheory_ZH_ToImm_exists_chart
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
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_91.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_glue_unit
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_84.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_b9.hex_fe.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_ext
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_f6.hex_32.Thm_ReciprocityTheory_L2DbarEstimates_exists_chart
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.TensEven
open TopologicalSpace
variable {X X' Y Y₀ : Scheme.{0}} {M : LB X} {M' : LB X'} {P : Type} [Fintype P] {pr : P → (X' ⟶ X)} {εp : P → ℤ}
variable {K : Type} [Fintype K]
namespace GlobalTheory.TensEven
theorem _root_.solution {S₀ : Scheme.{0}} (hM : M.IsLB) (hM' : M'.IsLB) (w : LB.Iso M' (LB.LinComb M pr εp))
    (hw : w.IsGen) {φ' : K → (Y ⟶ X')} {φ : K → (Y₀ ⟶ X)} {ε : K → ℤ} {ρ : P → (Y ⟶ Y₀)}
    (hψ : ∀ i a, φ' a ≫ pr i = ρ i ≫ φ a)
    {t' : LB.Gen (LB.LinComb M' φ' ε)} (ht' : t'.IsGen) {t : LB.Gen (LB.LinComb M φ ε)} (ht : t.IsGen)
    (p : Y ⟶ S₀) (e : S₀ ⟶ Y) (he : e ≫ p = 𝟙 _) (hp : Function.Surjective p.appTop.hom)
    (h : ∀ y J J', Good M y J → Good M' y J' →
      (∏ a, bwE w (e ≫ φ' a) y (fun i => J ((e ≫ φ' a) ≫ pr i)) (J' (e ≫ φ' a)) ^ ε a) * val t' e y J' =
        ∏ i, val t (e ≫ ρ i) y J ^ εp i)
    (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) (J J') (hJ : Good M z J) (hJ' : Good M' z J') :
    (∏ a, bwE w (r ≫ φ' a) z (fun i => J ((r ≫ φ' a) ≫ pr i)) (J' (r ≫ φ' a)) ^ ε a) * val t' r z J' =
      ∏ i, val t (r ≫ ρ i) z J ^ εp i := by
  choose u hu using fun q : (K → P → M.ι) × (K → M'.ι) => exists_ratioE w hψ t' t q.1 q.2
  obtain ⟨s, hs⟩ := glue_unit (⊤ : Y.Opens)
    (fun q : (K → P → M.ι) × (K → M'.ι) =>
      LB.wchart (LB.LinComb M pr εp) φ' q.1 ⊓ LB.wchart M' φ' q.2) (fun _ => le_top)
    (fun y _ => by
      choose a ha using fun k i => exists_chart hM (pr i (φ' k y))
      choose b hb using fun k => exists_chart hM' (φ' k y)
      exact Opens.mem_iSup.2 ⟨(a, b), Set.mem_iInter.2 fun k => Set.mem_iInter.2 (ha k), Set.mem_iInter.2 hb⟩) u
    (fun q q' y hy => (hu q _ (𝟙 Y) y hy.1).trans ((ratioE_trans w hw hψ ht' ht (𝟙 Y) y hy.1 hy.2).trans
      (hu q' _ (𝟙 Y) y hy.2).symm))
  obtain ⟨a, ha⟩ := hp s.val
  have key : ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) (J J'), Good M z J → Good M' z J' →
      ((∏ a, bwE w (r ≫ φ' a) z (fun i => J ((r ≫ φ' a) ≫ pr i)) (J' (r ≫ φ' a)) ^ ε a) * val t' r z J' *
        (∏ i, val t (r ≫ ρ i) z J ^ εp i)⁻¹).val = gs (r ≫ p) z ⊤ a := by
    intro Z r z J J' hJ hJ'
    have hm : r z ∈ LB.wchart (LB.LinComb M pr εp) φ' (fun a i => J ((r ≫ φ' a) ≫ pr i)) ⊓
        LB.wchart M' φ' (fun a => J' (r ≫ φ' a)) :=
      ⟨Set.mem_iInter.2 fun a => Set.mem_iInter.2 fun i => hJ ((r ≫ φ' a) ≫ pr i), hJ'.mem _ r⟩
    have v : ∏ i, val t (r ≫ ρ i) z J ^ εp i = ∏ i, gm (r ≫ ρ i) z (LB.wchart M φ (fun a => J ((r ≫ φ' a) ≫ pr i)))
        (t.s (fun a => J ((r ≫ φ' a) ≫ pr i))) ^ εp i := Finset.prod_congr rfl fun i _ =>
      congrArg (· ^ εp i) (val_of t _ z J _ (fun a => by rw [Category.assoc, Category.assoc, hψ]))
    rw [v]
    have w₁ := (hu (fun a i => J ((r ≫ φ' a) ≫ pr i), fun a => J' (r ≫ φ' a)) Z r z hm).symm.trans
      ((congrArg (gm r z _) (hs _).symm).trans (gm_res r z le_top hm s))
    exact (congrArg Units.val w₁).trans ((gs_unit r z ⊤ trivial _).symm.trans
      ((congrArg (gs r z ⊤) ha.symm).trans (gs_pull r p z ⊤ trivial a)))
  have a1 : a = 1 := fn_ext fun y _ => by
    choose I hI using fun χ : S₀ ⟶ X => exists_chart hM (χ y)
    choose I' hI' using fun χ : S₀ ⟶ X' => exists_chart hM' (χ y)
    have := key _ e y I I' hI hI'
    rw [h y I I' hI hI', mul_inv_cancel, he] at this
    rw [← this, gs_eq _ y ⊤ trivial, map_one, map_one, Units.val_one]
  have := key Z r z J J' hJ hJ'
  rw [a1, gs_eq _ z ⊤ trivial, map_one, map_one] at this
  exact mul_inv_eq_one.1 (Units.ext this)
end GlobalTheory.TensEven
