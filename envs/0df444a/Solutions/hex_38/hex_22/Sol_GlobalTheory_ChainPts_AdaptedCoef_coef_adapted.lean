-- Prove2me | solution 1 for GlobalTheory.ChainPts.AdaptedCoef.coef_adapted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-17T22:07:24.037213+00:00
-- url     : https://prove2.me/submissions/d22c0232-6957-45f1-b8df-3a3b04c78e7b

import Mathlib
import Definitions.hex_63.hex_94.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GrNormCompCast
import Definitions.hex_d9.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReprMapOfBasis
import Theorems.hex_0f.hex_cb.Thm_GlobalTheory_ChainPts_AdaptedCoef_repr_q
import Theorems.hex_2a.hex_53.Thm_GlobalTheory_ChainPts_AdaptedCoef_repr_i
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f9.hex_c2.Thm_GlobalTheory_FrameGen_TraitBasis_basis
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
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
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.QCoh GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ChainPts
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.Twist (resM app_resM)
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.AdaptedCoef
variable {X : Scheme.{0}} {F F₁ : X.Modules} {r r' : ℕ} {σ : Fin r' → Fin r} {U W : X.Opens}
  {s : Fin r → Γ(F, U)}
namespace GlobalTheory.ChainPts.AdaptedCoef
theorem _root_.solution : ∀ {X : Scheme.{0}} {F F₁ : X.Modules} (i : F₁ ⟶ F) (q : F ⟶ F₁), i ≫ q = 𝟙 F₁ → ∀ {r r' : ℕ} (σ : Fin r' → Fin r), Function.Injective σ → ∀ {U U' : X.Opens} (s : Fin r → Γ(F, U)) (s' : Fin r → Γ(F, U')) (hs : GlobalTheory.VB.IsFrame s) (hs' : GlobalTheory.VB.IsFrame s'), (∀ k, i.app U (q.app U (s (σ k))) = s (σ k)) → (∀ j, j ∉ Set.range σ → q.app U (s j) = 0) → (∀ k, i.app U' (q.app U' (s' (σ k))) = s' (σ k)) → (∀ j, j ∉ Set.range σ → q.app U' (s' j) = 0) → ∀ (h₁ : GlobalTheory.VB.IsFrame (fun k => q.app U (s (σ k)))) (h₁' : GlobalTheory.VB.IsFrame (fun k => q.app U' (s' (σ k)))) (d : Bool) (l : Fin r'), (∀ k, coef d h₁ h₁' k l = coef d hs hs' (σ k) (σ l)) ∧ ∀ j, j ∉ Set.range σ → coef d hs hs' j (σ l) = 0 := by
  intro X F F₁ i q _ r r' σ hσ U U' s s' hs hs' hi hz hi' hz' h₁ h₁' d l
  cases d
  · refine ⟨fun k => ?_, fun j hj => ?_⟩
    · change (h₁.basis inf_le_left).repr (resM F₁ inf_le_right (q.app U' (s' (σ l)))) k =
        (hs.basis inf_le_left).repr (resM F inf_le_right (s' (σ l))) (σ k)
      rw [← app_resM, repr_q q hσ hs hz h₁]
    · change (hs.basis inf_le_left).repr (resM F inf_le_right (s' (σ l))) j = 0
      rw [← hi' l, ← app_resM]
      exact repr_i i q hs hi h₁ _ _ j hj
  · refine ⟨fun k => ?_, fun j hj => ?_⟩
    · change (h₁'.basis inf_le_right).repr (resM F₁ inf_le_left (q.app U (s (σ k)))) l =
        (hs'.basis inf_le_right).repr (resM F inf_le_left (s (σ k))) (σ l)
      rw [← app_resM, repr_q q hσ hs' hz' h₁']
    · change (hs'.basis inf_le_right).repr (resM F inf_le_left (s j)) (σ l) = 0
      rw [← repr_q q hσ hs' hz' h₁', app_resM, hz j hj, map_zero, map_zero, Finsupp.zero_apply]
end GlobalTheory.ChainPts.AdaptedCoef
