-- Prove2me | Definitions.hex_2c.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFrameCokernelP
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFrameCokernelP
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:29:42.340816+00:00
-- url     : https://prove2.me/theorems/2c8eee4e-0d3a-5066-ae81-b2da63e66cb5
-- title:
--   Exists Is Frame Cokernel P
-- statement:
--   Definitions and structural lemmas for Exists Is Frame Cokernel P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsFrameCokernelP.lean

import Mathlib
import Definitions.hex_69.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUniOne
import Definitions.hex_c2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientBundleFrameExists
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_3b.hex_c9.Thm_GlobalTheory_CurveDens_IsCosSq_symm
import Theorems.hex_66.hex_42.Thm_GlobalTheory_FlagChain_Le_trans
import Theorems.hex_0b.hex_df.Thm_GlobalTheory_FlagChain_Same_trans
import Theorems.hex_87.hex_dd.Thm_GlobalTheory_FlagFibre_IsBlockSL2Embedding_card
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_f9.hex_c2.Thm_GlobalTheory_FrameGen_TraitBasis_basis
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_2a.hex_80.Thm_GlobalTheory_VB_Sub_incl_app_mem
import Theorems.hex_14.hex_7c.Thm_GlobalTheory_Vert_Flag_Adjacent_symm
import Theorems.hex_df.hex_81.Thm_GlobalTheory_Vert_Flag_SameStep_symm
import Theorems.hex_a8.hex_6e.Thm_GlobalTheory_WeightFamily_Reading_Isometric_cast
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open GlobalTheory GlobalTheory.VB GlobalTheory.LieFilt
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM germ_resM)
open scoped Classical
namespace GlobalTheory.GrFilt
variable {X : Scheme.{0}} [IsIntegral X] {ι : Type} [Fintype ι] {L : X.Modules} {E E' : ι → X.Modules} {r : ι → ℕ}
def genSpan (o : ι → ℕ) (T : ∀ a, E a ⟶ L) (k : ℕ) : Submodule X.functionField (genStalk L) :=
  Submodule.span X.functionField {v | ∃ a, o a < k ∧ ∃ (V : X.Opens) (h : genericPoint X ∈ V) (s : Γ(E a, V)),
    L.presheaf.germ V _ h ((T a).app V s) = v}
def filtSub (o : ι → ℕ) (T : ∀ a, E a ⟶ L) (k : ℕ) : Sub L := Sub.ofGeneric (genSpan o T k)
def AdaptedAt (o : ι → ℕ) (T : ∀ a, E a ⟶ L) (u : ∀ a, E a ⟶ E' a) {V : X.Opens} (f : ∀ a, Fin (r a) → Γ(E a, V))
    (f' : ∀ a, Fin (r a) → Γ(E' a, V)) (hf' : ∀ a, IsFrame (f' a)) (c : (Σ a, Fin (r a)) → Γ(L, V))
    (hc : IsFrame c) : Prop :=
  ∀ a i, (∀ z : Σ a, Fin (r a), o a < o z.1 → (hc.basis le_rfl).repr ((T a).app V (f a i)) z = 0) ∧
    ∀ j, (hc.basis le_rfl).repr ((T a).app V (f a i)) ⟨a, j⟩ = ((hf' a).basis le_rfl).repr ((u a).app V (f a i)) j
theorem genSpan_mono (o : ι → ℕ) (T : ∀ a, E a ⟶ L) {k l : ℕ} (h : k ≤ l) : genSpan o T k ≤ genSpan o T l :=
  Submodule.span_mono fun _ ⟨a, ha, rest⟩ => ⟨a, lt_of_lt_of_le ha h, rest⟩
theorem app_mem_filtSub (o : ι → ℕ) (T : ∀ a, E a ⟶ L) (a : ι) {k : ℕ} (hk : o a < k) (V : X.Opens) (s : Γ(E a, V)) :
    (T a).app V s ∈ (filtSub o T k).sec V :=
  fun h => Submodule.subset_span ⟨a, hk, V, h, s, rfl⟩
def stepMap (o : ι → ℕ) (T : ∀ a, E a ⟶ L) (k : ℕ) : (filtSub o T k).toMod ⟶ (filtSub o T (k + 1)).toMod :=
  (filtSub o T (k + 1)).lift (filtSub o T k).incl fun V s h =>
    genSpan_mono o T (Nat.le_succ k) ((filtSub o T k).incl_app_mem s h)
def liftT (o : ι → ℕ) (T : ∀ a, E a ⟶ L) (a : ι) : E a ⟶ (filtSub o T (o a + 1)).toMod :=
  (filtSub o T (o a + 1)).lift (T a) fun V s => app_mem_filtSub o T a (Nat.lt_succ_self _) V s
end GlobalTheory.GrFilt
namespace GlobalTheory.GrFilt
variable {X : Scheme.{0}} {F : X.Modules} {U : X.Opens} {κ : Type} [Fintype κ]
def qFirst (Q : κ → Prop) [DecidablePred Q] : κ ≃ Fin (Fintype.card {z // Q z} + Fintype.card {z // ¬ Q z}) :=
  (Equiv.sumCompl Q).symm.trans ((Equiv.sumCongr (Fintype.equivFin _) (Fintype.equivFin _)).trans finSumFinEquiv)
end GlobalTheory.GrFilt
namespace GlobalTheory.GrFilt
variable {X : Scheme.{0}} [IsIntegral X] {ι : Type} [Fintype ι] {L : X.Modules} {E E' : ι → X.Modules}
variable (r : ι → ℕ) in

def FrameMem (o : ι → ℕ) (T : ∀ a, E a ⟶ L) (u : ∀ a, E a ⟶ E' a) : Prop :=
  ∀ (k : ℕ) (V : X.Opens) (f : ∀ a, Fin (r a) → Γ(E a, V)) (_ : ∀ a, IsFrame (f a)) (f' : ∀ a, Fin (r a) → Γ(E' a, V))
    (hf' : ∀ a, IsFrame (f' a)) (c : (Σ a, Fin (r a)) → Γ(L, V)) (hc : IsFrame c), AdaptedAt o T u f f' hf' c hc →
    ∀ (V' : X.Opens) (h : V' ≤ V) (a : (Σ a, Fin (r a)) → Γ(X, V')),
      (∑ z, a z • resM L h (c z)) ∈ (filtSub o T k).sec V' ↔ ∀ z, k ≤ o z.1 → a z = 0
variable (r : ι → ℕ) in

def GenSpanEq (o : ι → ℕ) (T : ∀ a, E a ⟶ L) (u : ∀ a, E a ⟶ E' a) : Prop :=
  ∀ (V : X.Opens) (f : ∀ a, Fin (r a) → Γ(E a, V)) (_ : ∀ a, IsFrame (f a)) (f' : ∀ a, Fin (r a) → Γ(E' a, V))
    (hf' : ∀ a, IsFrame (f' a)) (c : (Σ a, Fin (r a)) → Γ(L, V)) (hc : IsFrame c), AdaptedAt o T u f f' hf' c hc →
    ∀ (hV : genericPoint X ∈ V) (k : ℕ),
      genSpan o T k = Submodule.span X.functionField ((fun z => L.presheaf.germ V _ hV (c z)) '' {z | o z.1 < k})
variable (r : ι → ℕ) in

def IsProj (o : ι → ℕ) (T : ∀ a, E a ⟶ L) (u : ∀ a, E a ⟶ E' a) (b : ι) (κ : (filtSub o T (o b + 1)).toMod ⟶ E' b) :
    Prop :=
  ∀ (V : X.Opens) (f : ∀ a, Fin (r a) → Γ(E a, V)) (_ : ∀ a, IsFrame (f a)) (f' : ∀ a, Fin (r a) → Γ(E' a, V))
    (hf' : ∀ a, IsFrame (f' a)) (c : (Σ a, Fin (r a)) → Γ(L, V)) (hc : IsFrame c), AdaptedAt o T u f f' hf' c hc →
    ∀ (z : Σ a, Fin (r a)) (t : Γ((filtSub o T (o b + 1)).toMod, V)), (filtSub o T (o b + 1)).incl.app V t = c z →
      κ.app V t = if h : z.1 = b then f' b (Fin.cast (congrArg r h) z.2) else 0
end GlobalTheory.GrFilt
end


