-- Prove2me | solution 1 for GlobalTheory.CoverHom.hom_on_affineCover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T01:57:24.735614+00:00
-- url     : https://prove2.me/submissions/5e09cd0c-d75d-4d6d-8ba3-f9f94f4aada6

import Mathlib
import Definitions.hex_a5.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPreChain
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndSurjectiveAppOfExactOfEpi
import Definitions.hex_ef.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsQuasicoherentOfLocallyIso
import Definitions.hex_f6.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomOfBasis
import Theorems.hex_a8.hex_8f.Thm_GlobalTheory_CoverHom_exists_hom_of_cover
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_4b.hex_e5.Thm_GlobalTheory_GenericFreeness_HasBasisAway_iSup
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_8c.hex_97.Thm_GlobalTheory_QCoh_appLinear_add
import Theorems.hex_b5.hex_50.Thm_GlobalTheory_QCoh_epi_iff_affineCover
import Theorems.hex_d9.hex_b1.Thm_GlobalTheory_QCoh_hom_eq_zero_iff_affineCover
import Theorems.hex_90.hex_1a.Thm_GlobalTheory_QCoh_isIso_iff_affineCover
import Theorems.hex_4b.hex_e8.Thm_GlobalTheory_QCoh_mono_iff_affineCover
import Theorems.hex_5b.hex_37.Thm_GlobalTheory_SectionsProduct_exists_sec_of_cover
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_09.hex_09.Thm_GlobalTheory_TwistLoc_exists_sec_of_cover
import Theorems.hex_c6.hex_de.Thm_GlobalTheory_Twist_exists_sec_of_cover
import Theorems.hex_94.hex_30.Thm_GlobalTheory_Twist_sec_ext_of_cover
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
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
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul sec_ext_of_cover exists_sec_of_cover)
open GlobalTheory GlobalTheory.CoverHom
variable {X : Scheme.{0}} {F G : X.Modules}
namespace GlobalTheory.CoverHom
theorem _root_.solution : ∀ (X : Scheme.{0}) (F G : X.Modules) [F.IsQuasicoherent] [G.IsQuasicoherent] (ι : Type) (V : ι → X.Opens), (∀ i, IsAffineOpen (V i)) → iSup V = ⊤ → ((∀ i j, IsAffineOpen (V i ⊓ V j)) → ∀ φ : ∀ i, Γ(F, V i) →ₗ[Γ(X, V i)] Γ(G, V i), (∀ i j, ∃ ψ : Γ(F, V i ⊓ V j) →ₗ[Γ(X, V i ⊓ V j)] Γ(G, V i ⊓ V j), (∀ s, ψ (resM F inf_le_left s) = resM G inf_le_left (φ i s)) ∧ ∀ s, ψ (resM F inf_le_right s) = resM G inf_le_right (φ j s)) → ∃ u : F ⟶ G, ∀ i s, u.app (V i) s = φ i s) ∧ (∀ u v : F ⟶ G, (∀ i s, u.app (V i) s = v.app (V i) s) → u = v) ∧ (∀ u : F ⟶ G, (∀ i, Function.Surjective (u.app (V i))) → Epi u) ∧ (∀ u : F ⟶ G, (∀ i, Function.Injective (u.app (V i))) → Mono u) ∧ (∀ u : F ⟶ G, (∀ i, Function.Bijective (u.app (V i))) → IsIso u) ∧ ∀ u : F ⟶ G, (cokernel u).IsQuasicoherent ∧ ∀ W : X.Opens, IsAffineOpen W → Function.Surjective ((cokernel.π u).app W) ∧ ∀ t, (cokernel.π u).app W t = 0 ↔ ∃ s, u.app W s = t := by
  intro X F G _ _ ι V hV hc
  have hcov : IsOpenCover V := hc
  refine ⟨fun hVV φ hφ => exists_hom_of_cover V hV hc hVV φ hφ, fun u v h => ?_,
    fun u h => (GlobalTheory.QCoh.epi_iff_affineCover V hcov hV u).2 h, fun u h => (GlobalTheory.QCoh.mono_iff_affineCover V hcov hV u).2 h,
    fun u h => (GlobalTheory.QCoh.isIso_iff_affineCover V hcov hV u).2 h, fun u => ⟨inferInstance, fun W hW =>
      ⟨GlobalTheory.QCoh.surjective_cokernel_π_app u hW, fun t => GlobalTheory.QCoh.exact_cokernel_π_app u hW t⟩⟩⟩
  refine sub_eq_zero.1 ((GlobalTheory.QCoh.hom_eq_zero_iff_affineCover V hcov hV (u - v)).2 fun i s => ?_)
  have e : (u - v).app (V i) s + v.app (V i) s = u.app (V i) s := by
    change GlobalTheory.QCoh.appLinear (u - v) (V i) s + GlobalTheory.QCoh.appLinear v (V i) s = GlobalTheory.QCoh.appLinear u (V i) s
    rw [← LinearMap.add_apply, ← GlobalTheory.QCoh.appLinear_add, sub_add_cancel]
  rw [h i s] at e
  exact add_eq_right.1 e
end GlobalTheory.CoverHom
