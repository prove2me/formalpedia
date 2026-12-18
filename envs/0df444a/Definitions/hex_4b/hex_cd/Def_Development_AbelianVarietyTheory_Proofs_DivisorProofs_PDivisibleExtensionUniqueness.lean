-- Prove2me | Definitions.hex_4b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleExtensionUniqueness
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleExtensionUniqueness
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:00:46.85185+00:00
-- url     : https://prove2.me/theorems/4bcd7d25-877f-57ce-b544-1bbcfd741a6e
-- title:
--   PDivisible Extension Uniqueness
-- statement:
--   Definitions and structural lemmas for PDivisible Extension Uniqueness, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivisibleExtensionUniqueness.lean

import Mathlib
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_3c.hex_04.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HenselianLocalRingOfIsAdicComplete_9ef685ba288a59a1
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_97.hex_5b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CubeTheorem_0981a103bc2b86e9
import Definitions.hex_e8.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgHomCompEq
import Definitions.hex_c9.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PowFlatLocallyQuasiFinite
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_34.hex_56.Thm_GlobalTheory_AdicColimit_IsAdicColimit_hom_ext
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_8e.hex_d1.Thm_GlobalTheory_ConstThickening_res_app
import Theorems.hex_5a.hex_ee.Thm_GlobalTheory_CoverGlue_hom_ext
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_2b.hex_1b.Thm_GlobalTheory_FrameMove_comp_pow
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_b7.hex_08.Thm_GlobalTheory_FullSpread_GeomAt_push
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_38.hex_0f.Thm_GlobalTheory_GenScheme_hom_ext
import Theorems.hex_17.hex_9b.Thm_GlobalTheory_GeneratorLaw_Rep_inv
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_57.hex_ab.Thm_GlobalTheory_GroupGlue_MulCompat_inv
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_2b.hex_7b.Thm_GlobalTheory_KS_DerMorK_res_app
import Theorems.hex_1e.hex_89.Thm_GlobalTheory_KS_DerMor_res_app
import Theorems.hex_d1.hex_d1.Thm_GlobalTheory_KS_GlueDer_res_app
import Theorems.hex_56.hex_53.Thm_GlobalTheory_KernelYoneda_hom_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_6d.hex_a3.Thm_GlobalTheory_MatchCoord_MeetsOpens_hom_ext
import Theorems.hex_2e.hex_9d.Thm_GlobalTheory_MatchTerm_Cl_down
import Theorems.hex_96.hex_17.Thm_GlobalTheory_ModFam_IsLev_push
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_3b.hex_89.Thm_GlobalTheory_PointwiseRegular_hom_ext
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_d2.hex_87.Thm_GlobalTheory_Published_FormalAlgebraisation_Morphisms_hom_ext
import Theorems.hex_07.hex_d9.Thm_GlobalTheory_QuotientDescent_hom_ext
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_ac.hex_5b.Thm_GlobalTheory_RelExp_HolAt_inv
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ef.hex_96.Thm_GlobalTheory_SS_ArcInf_IsChart_hom_ext
import Theorems.hex_35.hex_07.Thm_GlobalTheory_SS_ArcInf_Red_inv
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_fd.hex_0a.Thm_GlobalTheory_Specialise_LocAt_hom_ext
import Theorems.hex_94.hex_df.Thm_GlobalTheory_Specialise_Specializes_inv
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_c7.hex_97.Thm_GlobalTheory_SymFrame_HasGen_inv
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_1c.hex_b6.Thm_GlobalTheory_TateIsoFieldExt_down
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_73.hex_af.Thm_GlobalTheory_TorsionSections_SecCond_push
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_9e.hex_35.Thm_GlobalTheory_UT_PhiOrder_Rep_inv
import Theorems.hex_7d.hex_b1.Thm_GlobalTheory_UT_SymFrame_GRep_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_22.hex_34.Thm_GlobalTheory_WeightPoint_HasWtGen_inv
import Theorems.hex_58.hex_66.Thm_GlobalTheory_ZH_PowSec_Reg_inv
import Theorems.hex_e1.hex_6b.Thm_GlobalTheory_ZH_TorusVal_NormIs_inv
import Theorems.hex_39.hex_d0.Thm_GlobalTheory_ZM_SFam_hom_ext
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
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_75.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_LowU_inv
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry NumberField MonObj WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.GroupBplus.Rigid
section Transport
variable {Z : Scheme.{0}} {T : Over Z} [GrpObj T]
def down {S : Scheme.{0}} {T' : Over S} [GrpObj T'] {f : S ⟶ Z} {φ : T'.left ⟶ T.left} (h : IsGrpPullback T' T f φ)
    (Y : Over S) (b : Y.left ⟶ Z) (hb : Y.hom ≫ f = b) : (Y ⟶ T') →* (Over.mk b ⟶ T) :=
  MonoidHom.mk' (fun z => Over.homMk (z.left ≫ φ) (by
      rw [Category.assoc, h.1.w, ← Category.assoc, Over.w]; exact hb))
    fun x y => by
      subst hb
      exact Over.OverMorphism.ext (h.2 Y x y _ _ rfl rfl).symm
end Transport
def push {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] {N : ℕ} {B C : Type} [CommRing B] [Algebra R B]
    [CommRing C] [Algebra R C] (φ : B →ₐ[R] C) (z : Tors G N B) : Tors G N C :=
  ⟨spOver φ ≫ z.1, by rw [← MonObj.comp_pow, z.2, MonObj.comp_one]⟩
section Key
variable {p : ℕ} [Fact p.Prime] {La : Type} [AddCommGroup La]
variable {R₁ R₂ K : Type} [CommRing R₁] [CommRing R₂] [Field K] [Algebra R₁ K] [Algebra R₂ K]
  {Z : Scheme.{0}} {T : Over Z} [GrpObj T] {T₁ : Over (Sp R₁)} [GrpObj T₁] {T₂ : Over (Sp R₂)} [GrpObj T₂]
  {T₀ : Over (Sp K)} [GrpObj T₀] {f₁ : Sp R₁ ⟶ Z} {f₂ : Sp R₂ ⟶ Z} {f₀ : Sp K ⟶ Z}
  {φ₁ : T₁.left ⟶ T.left} {φ₂ : T₂.left ⟶ T.left} {φ₀ : T₀.left ⟶ T.left}
  {G₁ : PDivGroup p R₁} {G₂ : PDivGroup p R₂} {G₀ : PDivGroup p K}
  {θ₁ : TorsionMap T₁ G₁} {θ₂ : TorsionMap T₂ G₂} {θ₀ : TorsionMap T₀ G₀}
  {τ₁ : La →+ G₁.Tate} {τ₂ : La →+ G₂.Tate} {τ₀ : La →+ G₀.Tate}
def Link (φ₁ : T₁.left ⟶ T.left) (θ₁ : TorsionMap T₁ G₁) (τ₁ : La →+ G₁.Tate) (φ₀ : T₀.left ⟶ T.left) (θ₀ : TorsionMap T₀ G₀)
    (τ₀ : La →+ G₀.Tate) (s : SemiHom (algebraMap R₁ K) G₀ G₁) : Prop :=
  (∀ x n a, (τ₀ x).pt n (s.app n a) = algebraMap R₁ K ((τ₁ x).pt n a)) ∧
    ∀ (n : ℕ) (B : Type) [CommRing B] [Algebra R₁ B] [Algebra K B] [IsScalarTower R₁ K B]
      (z : Tors T₁ (p ^ n) B) (z' : Tors T₀ (p ^ n) B), z.1.left ≫ φ₁ = z'.1.left ≫ φ₀ →
        ∀ a, θ₁.pt n B z a = θ₀.pt n B z' (s.app n a)
variable (h₁ : IsGrpPullback T₁ T f₁ φ₁) (h₂ : IsGrpPullback T₂ T f₂ φ₂) (h₀ : IsGrpPullback T₀ T f₀ φ₀)
  (hf : spMap (algebraMap R₁ K) ≫ f₁ = f₀) {s₁ : SemiHom (algebraMap R₁ K) G₀ G₁} {s₂ : SemiHom (algebraMap R₂ K) G₀ G₂}
  (l₁ : Link φ₁ θ₁ τ₁ φ₀ θ₀ τ₀ s₁) (l₂ : Link φ₂ θ₂ τ₂ φ₀ θ₀ τ₀ s₂) (hθ : θ₁.IsOpenNearZero) (n : ℕ)
  (hs : Function.Surjective (s₁.lift.app n))
end Key
section Descent
variable {R S K A A' A₀ : Type} [CommRing R] [CommRing S] [Field K] [Algebra R S] [Algebra S K] [Algebra R K]
  [IsScalarTower R S K] [CommRing A] [Bialgebra R A] [CommRing A'] [Bialgebra S A'] [CommRing A₀] [Bialgebra K A₀]
end Descent
def isoOfBijective {p : ℕ} {R : Type} [CommRing R] {G G' : PDivGroup p R} (f : G ⟶ G')
    (h : ∀ n, Function.Bijective (f.app n)) : G ≅ G' where
  hom := f
  inv := ⟨fun n => (BialgEquiv.ofBijective (f.app n) (h n)).symm, fun n => BialgHom.ext fun a => by
    obtain ⟨b, rfl⟩ := (h (n + 1)).2 a
    have k := fun m x => (BialgEquiv.ofBijective (f.app m) (h m)).symm_apply_apply x
    exact (congrArg (G'.res n) (k (n + 1) b)).trans
      ((k n _).symm.trans (congrArg (BialgEquiv.ofBijective (f.app n) (h n)).symm (res_app f n b).symm))⟩
  hom_inv_id := hom_ext fun n => BialgHom.ext fun a => (BialgEquiv.ofBijective (f.app n) (h n)).apply_symm_apply a
  inv_hom_id := hom_ext fun n => BialgHom.ext fun a => (BialgEquiv.ofBijective (f.app n) (h n)).symm_apply_apply a
section Main
variable {p : ℕ} [Fact p.Prime] {La : Type} [AddCommGroup La]
  {R S K : Type} [CommRing R] [CommRing S] [Field K] [Algebra R S] [Algebra S K] [Algebra R K] [IsScalarTower R S K]
  [IsDomain S] [IsIntegrallyClosed S] [IsAlgClosed K] [IsFractionRing S K]
  {Z : Scheme.{0}} {T : Over Z} [GrpObj T] {T₁ : Over (Sp R)} [GrpObj T₁] {T₂ : Over (Sp S)} [GrpObj T₂]
  {T₀ : Over (Sp K)} [GrpObj T₀] {f₁ : Sp R ⟶ Z} {f₂ : Sp S ⟶ Z} {f₀ : Sp K ⟶ Z}
  {φ₁ : T₁.left ⟶ T.left} {φ₂ : T₂.left ⟶ T.left} {φ₀ : T₀.left ⟶ T.left}
  {G₁ : PDivGroup p R} {G₂ : PDivGroup p S} {G₀ : PDivGroup p K}
  {θ₁ : TorsionMap T₁ G₁} {θ₂ : TorsionMap T₂ G₂} {θ₀ : TorsionMap T₀ G₀}
  {τ₁ : La →+ G₁.Tate} {τ₂ : La →+ G₂.Tate} {τ₀ : La →+ G₀.Tate}
  (h₁ : IsGrpPullback T₁ T f₁ φ₁) (h₂ : IsGrpPullback T₂ T f₂ φ₂) (h₀ : IsGrpPullback T₀ T f₀ φ₀)
  (hf₁ : spMap (algebraMap R S) ≫ f₁ = f₂) (hf₂ : spMap (algebraMap S K) ≫ f₂ = f₀)
  {s₁ : SemiHom (algebraMap R K) G₀ G₁} {s₂ : SemiHom (algebraMap S K) G₀ G₂}
  (l₁ : Link φ₁ θ₁ τ₁ φ₀ θ₀ τ₀ s₁) (l₂ : Link φ₂ θ₂ τ₂ φ₀ θ₀ τ₀ s₂)
  (hs₁ : ∀ n, Function.Bijective (s₁.lift.app n)) (hs₂ : ∀ n, Function.Bijective (s₂.lift.app n))
end Main
end GlobalTheory.GroupBplus.Rigid
end


