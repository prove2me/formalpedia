-- Prove2me | solution 1 for GlobalTheory.DescTriple.exists_triple_of_group_sepB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T03:04:07.985405+00:00
-- url     : https://prove2.me/submissions/815ed9d7-d691-48c2-b4c9-0015e90014c3

import Mathlib
import Definitions.hex_dc.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FromBaseAlt
import Definitions.hex_50.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingActionExtendDescendedSemiAbelianStatement
import Definitions.hex_38.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartRingActionCompatibleExtendedStatement
import Definitions.hex_97.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRigidifiedSymmetricCubicalBundleExtensionStatement
import Definitions.hex_e2.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidCubicalExtensionPullbackOfToricChartStatement
import Definitions.hex_88.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdjointnessIsoExtendsDescendedGroupStatement
import Definitions.hex_8e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalPolarisationIsoExtendsDescendedGroupStatement
import Definitions.hex_7e.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTripleOnDescendedGroup
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_5e.hex_99.Thm_GlobalTheory_EndCalc_Rep_cub
import Theorems.hex_f4.hex_63.Thm_GlobalTheory_EvenTriv_Compat_cub
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_51.hex_78.Thm_GlobalTheory_HeckeTate_IsUnimod_adj
import Theorems.hex_06.hex_c0.Thm_GlobalTheory_PrincipalIntegral_sym
import Theorems.hex_73.hex_bf.Thm_GlobalTheory_Published_AbelianDeRham_Free_prim
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_58.hex_24.Thm_GlobalTheory_ShFam_Amb_cm
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_56.hex_81.Thm_GlobalTheory_T_chart_ringAction_compatible_extended
import Theorems.hex_8e.hex_59.Thm_GlobalTheory_T_exists_rigidified_symmetric_cubicalBundle_extension
import Theorems.hex_e9.hex_52.Thm_GlobalTheory_T_exists_ringAction_extend_descended_semiAbelian
import Theorems.hex_18.hex_d4.Thm_GlobalTheory_T_hermitianAdjointnessIso_extends_descendedGroup
import Theorems.hex_7b.hex_8a.Thm_GlobalTheory_T_principalPolarisationIso_extends_descendedGroup
import Theorems.hex_28.hex_8e.Thm_GlobalTheory_T_rigidCubicalExtension_pullback_of_toricChart
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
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
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_69.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pullCubCancel
import Theorems.hex_d9.hex_c4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabCancel
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.DescTriple
namespace GlobalTheory.DescTriple
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H} (Xo : Moduli Dw l) (c : Coeff l) (φ : InvFun (𝓞 E)), 1 ≤ Dw.p + Dw.q → IsPolFan H.bar (min Dw.p Dw.q) φ → NoSelfInt H.bar (min Dw.p Dw.q) φ → ∀ {Z : Scheme.{0}} (zs : Z ⟶ Sp c.F) (i : Xo.XF c ⟶ Z) (OZ : LB Z) (N d : ℕ) (J : Z.IdealSheafData) {S : Scheme.{0}} (π : S ⟶ Z) (j : Xo.XF c ⟶ S) [IsOpenImmersion j] (BD : EffCartierData S), GlobalTheory.UPoinc.UPoinOnX Xo c φ zs i OZ N d J π j BD → SepB Xo c φ j → (∀ x : S, x ∉ Set.range j → UPre Xo c φ j BD d x) → ∀ (tF : SAB H (Xo.XF c)), SABMap tF Xo.univ.t (pullback.fst _ _) → ∀ (G : Over S) [GrpObj G] [IsCommMonObj G] (e : tF.G.left ⟶ G.left), IsSemiAbelian G → IsGrpPullback tF.G G j e → (∀ {k : Type} [Field k] {m n : ℕ} (C : MonoFam Xo c φ (ChartRing k m n)), IsTaut C → ∀ ξ : Sp (ChartRing k m n) ⟶ S, C.y ≫ j = jK _ ≫ ξ → ∀ (tK : SAB H (Sp (FractionRing (ChartRing k m n)))) (a : SABMap tK C.t (jK _)) (b : SABMap tK tF C.y), ∃ πC : C.t.G.left ⟶ G.left, IsGrpPullback C.t.G G ξ πC ∧ a.φ ≫ πC = b.φ ≫ e) → ∃ t : SAB H S, abLocus t.G = abLocus G ∧ Nonempty (SABMap tF t j) ∧ ∀ {k : Type} [Field k] {m n : ℕ} (C : MonoFam Xo c φ (ChartRing k m n)), IsTaut C → ∀ ξ : Sp (ChartRing k m n) ⟶ S, C.y ≫ j = jK _ ≫ ξ → Nonempty (SABMap C.t t ξ) := by
  intro E _ _ _ H Dw l Xo c φ hpq hfan hns Z zs i OZ N d J S π j _ BD hU _hSep hPre tF mF G _ _ e hsemi he hch
  obtain ⟨act, hact⟩ := GlobalTheory.T.exists_ringAction_extend_descended_semiAbelian Xo c φ hpq hfan hns zs i OZ N d J π j BD hU hPre tF mF G e hsemi he hch
  obtain ⟨PP, cub, sym, cm, hcm, hce, hlin⟩ :=
    GlobalTheory.T.exists_rigidified_symmetric_cubicalBundle_extension Xo c φ hpq hfan hns zs i OZ N d J π j BD hU hPre tF mF G e hsemi he hch
  have adj := GlobalTheory.T.hermitianAdjointnessIso_extends_descendedGroup Xo c φ hpq hfan hns zs i OZ N d J π j BD hU hPre tF mF G e hsemi he hch act hact PP cub cm
    hcm hce hlin
  have prim := GlobalTheory.T.principalPolarisationIso_extends_descendedGroup Xo c φ hpq hfan hns zs i OZ N d J π j BD hU hPre tF mF G e hsemi he hch act hact PP cub cm
    hcm hce hlin
  let t : SAB H S := ⟨G, hsemi, act, PP, cub, sym, adj, prim⟩
  refine ⟨t, rfl, ⟨⟨cm, hcm ▸ he, hce, fun a => by rw [hcm]; exact hact a, hlin⟩⟩, ?_⟩
  intro k _ m n C hC ξ hξ
  obtain ⟨tK, ⟨a⟩, ⟨mU⟩⟩ := C.gen
  obtain ⟨b, -⟩ := sabCancel pullCubCancel E H _ _ _ Xo.univ.t tF tK (pullback.fst _ _) C.y mF mU
  obtain ⟨πC, hπ, hab⟩ := hch C hC ξ hξ tK a b
  have hactC := GlobalTheory.T.chart_ringAction_compatible_extended C.t G ξ πC hsemi hπ act tK a (b.φ ≫ e) (fun u => by
    rw [← Category.assoc, b.act u, Category.assoc, hact u, Category.assoc]) hab
  obtain ⟨cm', hcm', hce', hlin'⟩ :=
    GlobalTheory.T.rigidCubicalExtension_pullback_of_toricChart C.t G ξ πC hsemi hπ PP cub tF j e cm hcm hce hlin C.y hξ tK a b hab
  exact ⟨⟨cm', hcm' ▸ hπ, hce', fun u => by rw [hcm']; exact hactC u, hlin'⟩⟩
end GlobalTheory.DescTriple
