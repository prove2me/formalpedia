-- Prove2me | solution 1 for GlobalTheory.AbDatum.sqMap_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:09:14.69558+00:00
-- url     : https://prove2.me/submissions/88e03d13-a8bd-4207-a496-6e924b15be06

import Mathlib
import Definitions.hex_69.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobPullHomExtAffine
import Definitions.hex_07.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsingletonOfFibres
import Definitions.hex_aa.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianShortExact
import Definitions.hex_b1.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftLeftFst
import Definitions.hex_fe.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerfectPairingDualSymplectic
import Definitions.hex_5c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocOfBijectiveLiftSemi
import Definitions.hex_ab.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeOnAff
import Definitions.hex_52.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasicoherentHomFromAffine
import Definitions.hex_b6.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeAffineBaseChange
import Definitions.hex_0a.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeSubbundleCorrespondentExists
import Definitions.hex_65.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeCorrespondenceUniqueRight
import Definitions.hex_22.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeCorrespondenceUniqueLeftStatement
import Definitions.hex_7f.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeCorrespondenceSurjective
import Definitions.hex_a3.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemePullbackFstComm
import Definitions.hex_12.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeCorrespondenceLinear
import Definitions.hex_91.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPullbackDeRhamMapExists
import Definitions.hex_a5.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateFiltrationDeRhamFirst
import Definitions.hex_f4.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateFiltrationDeRhamSecond
import Definitions.hex_88.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateFiltrationHodgeSubSecond
import Definitions.hex_fd.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoOfEpiVectorBundleSameRank
import Definitions.hex_36.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamHodgeSubbundleExists
import Definitions.hex_92.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModificationLineBundleGlobalSectionsDimPullEq
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceSpecOfIsLocalRing
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_fa.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplOfIff
import Definitions.hex_31.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AbelianLocusOpenFamilyOverLevel
import Definitions.hex_af.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDeRhamRingActionStatement
import Definitions.hex_37.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeInclusionEquivariantStatement
import Definitions.hex_1b.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationPairingEquivariantStatement
import Definitions.hex_bb.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusEquivariantDeRhamStatement
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianExtensionOverNormalBaseStatement
import Definitions.hex_c1.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiabelianAbelianNearGenericPointStatement
import Definitions.hex_0b.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianGenericExtendsOverOpen
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_34.hex_56.Thm_GlobalTheory_AdicColimit_IsAdicColimit_hom_ext
import Theorems.hex_5a.hex_ee.Thm_GlobalTheory_CoverGlue_hom_ext
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_38.hex_0f.Thm_GlobalTheory_GenScheme_hom_ext
import Theorems.hex_56.hex_53.Thm_GlobalTheory_KernelYoneda_hom_ext
import Theorems.hex_6d.hex_a3.Thm_GlobalTheory_MatchCoord_MeetsOpens_hom_ext
import Theorems.hex_3b.hex_89.Thm_GlobalTheory_PointwiseRegular_hom_ext
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_d2.hex_87.Thm_GlobalTheory_Published_FormalAlgebraisation_Morphisms_hom_ext
import Theorems.hex_07.hex_d9.Thm_GlobalTheory_QuotientDescent_hom_ext
import Theorems.hex_ef.hex_96.Thm_GlobalTheory_SS_ArcInf_IsChart_hom_ext
import Theorems.hex_fd.hex_0a.Thm_GlobalTheory_Specialise_LocAt_hom_ext
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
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
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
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
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.DeRham GlobalTheory.DeRhamSheaf GlobalTheory.AbDual GlobalTheory.Cris GlobalTheory.CechPic
open GlobalTheory.Published GlobalTheory.Published.AbelianDeRham GlobalTheory.PrincipalPolPairing
open GlobalTheory.QCoh (appLinear)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbDatum
variable {O : Type} [CommRing O] {T : Scheme.{0}} {A : Over T} [GrpObj A] {g : ℕ} {H : T.Modules}
  {e : ∀ (V : T.Opens) (hV : IsAffineOpen V), Γ(H, V) ≃ₗ[Γ(T, V)] primDR (onAff A hV)}
variable {P : LB (A ⊗ A).left}
omit [GrpObj A]
namespace GlobalTheory.AbDatum
theorem _root_.solution {S₁ S₂ : Scheme.{0}} {A₁ : Over S₁} {A₂ : Over S₂} {b : S₂ ⟶ S₁} {π : A₂.left ⟶ A₁.left}
    (w : π ≫ A₁.hom = A₂.hom ≫ b) {f₁ : A₁.left ⟶ A.left} {f₂ : A₂.left ⟶ A.left} (eπ : π ≫ f₁ = f₂)
    {m : (A₁ ⊗ A₁).left ⟶ (A ⊗ A).left} {m' : (A₂ ⊗ A₂).left ⟶ (A ⊗ A).left}
    (m₁ : m ≫ (fst A A).left = (fst A₁ A₁).left ≫ f₁) (m₂ : m ≫ (snd A A).left = (snd A₁ A₁).left ≫ f₁)
    (m₁' : m' ≫ (fst A A).left = (fst A₂ A₂).left ≫ f₂) (m₂' : m' ≫ (snd A A).left = (snd A₂ A₂).left ≫ f₂) :
    m' = sqMap w ≫ m := by
  have e₁ : sqMap w ≫ (fst A₁ A₁).left = (fst A₂ A₂).left ≫ π := pullback.lift_fst _ _ _
  have e₂ : sqMap w ≫ (snd A₁ A₁).left = (snd A₂ A₂).left ≫ π := pullback.lift_snd _ _ _
  apply pullback.hom_ext
  · change m' ≫ (fst A A).left = (sqMap w ≫ m) ≫ (fst A A).left
    rw [Category.assoc, m₁, m₁', ← Category.assoc, e₁, Category.assoc, eπ]
  · change m' ≫ (snd A A).left = (sqMap w ≫ m) ≫ (snd A A).left
    rw [Category.assoc, m₂, m₂', ← Category.assoc, e₂, Category.assoc, eπ]
end GlobalTheory.AbDatum
