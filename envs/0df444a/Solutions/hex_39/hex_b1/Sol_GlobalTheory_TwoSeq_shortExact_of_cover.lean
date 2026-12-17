-- Prove2me | solution 1 for GlobalTheory.TwoSeq.shortExact_of_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:11:56.991599+00:00
-- url     : https://prove2.me/submissions/19172069-284f-4b4c-8f5c-8e63179a5789

import Mathlib
import Definitions.hex_c1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictsTo
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortExactOfCover
import Theorems.hex_c6.hex_1d.Thm_GlobalTheory_TwoSeq_hom_ext_cover
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_bb.hex_63.Thm_Formalism_L2_Theta_PhiYupTied_kernel
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_c4.hex_c3.Thm_GlobalTheory_Conormal_map_comp
import Theorems.hex_75.hex_a7.Thm_GlobalTheory_CubeLift_app_app
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_27.hex_e5.Thm_GlobalTheory_ModelSum_map_comp
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_0f.hex_63.Thm_GlobalTheory_QCoh_pullbackSections_res
import Theorems.hex_25.hex_79.Thm_GlobalTheory_QCoh_pullback_map_app_pullbackSections
import Theorems.hex_0a.hex_bf.Thm_GlobalTheory_QCoh_res_pullbackSections
import Theorems.hex_61.hex_a3.Thm_GlobalTheory_SecAdicSum_comp_eq_zero
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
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
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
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
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace
open GlobalTheory.VB GlobalTheory.FlagLocal
open GlobalTheory.QCoh (pullbackSections res_pullbackSections pullbackSections_res pullback_map_app_pullbackSections app_app)
open GlobalTheory.Twist (resM resM_resM resM_self app_resM)
open GlobalTheory GlobalTheory.TwoSeq
local notation "pb" => Scheme.Modules.pullback
local notation "pf" => Scheme.Modules.pushforward
local notation "adj" => Scheme.Modules.pullbackPushforwardAdjunction
variable {X T : Scheme.{0}} {ι : Type} {T' S : ι → Scheme.{0}} {a : T ⟶ X} {a' : ∀ i, T' i ⟶ X}
  {b : ∀ i, S i ⟶ T' i} {c : ∀ i, S i ⟶ T} [IsOpenImmersion a] [∀ i, IsOpenImmersion (a' i)]
  [∀ i, IsOpenImmersion (b i)] [∀ i, IsOpenImmersion (c i)] (w : ∀ i, b i ≫ a' i = c i ≫ a)
  (hS : ∀ i, a.opensRange ⊓ (a' i).opensRange ≤ (c i ≫ a).opensRange)
  (hd : ∀ i j, i ≠ j → (a' i).opensRange ⊓ (a' j).opensRange ≤ a.opensRange)
  (hc : ∀ x : X, x ∈ a.opensRange ∨ ∃ i, x ∈ (a' i).opensRange)
include hc
namespace GlobalTheory.TwoSeq
theorem _root_.solution (K : ShortComplex X.Modules) (h : (K.map (pb a)).ShortExact)
    (h' : ∀ i, (K.map (pb (a' i))).ShortExact) : K.ShortExact := by
  have z : ∀ {F G : X.Modules} (f : F ⟶ G), (pb a).map f = 0 → (∀ i, (pb (a' i)).map f = 0) → f = 0 :=
    fun f e e' => hom_ext_cover hc (by rw [e, Functor.map_zero]) fun i => by rw [e', Functor.map_zero]
  have m : ∀ {Y : Scheme.{0}} (j : Y ⟶ X), (K.map (pb j)).ShortExact → ∀ {F : X.Modules} (g : F ⟶ K.X₁),
      g ≫ K.f = 0 → (pb j).map g = 0 := fun j hj F g e => by
    haveI : Mono ((pb j).map K.f) := hj.mono_f
    rw [← cancel_mono ((pb j).map K.f), ← Functor.map_comp, e, Functor.map_zero, zero_comp]
  have ep : ∀ {Y : Scheme.{0}} (j : Y ⟶ X), (K.map (pb j)).ShortExact → ∀ {F : X.Modules} (g : K.X₃ ⟶ F),
      K.g ≫ g = 0 → (pb j).map g = 0 := fun j hj F g e => by
    haveI : Epi ((pb j).map K.g) := hj.epi_g
    rw [← cancel_epi ((pb j).map K.g), ← Functor.map_comp, e, Functor.map_zero, comp_zero]
  have ex : ∀ {Y : Scheme.{0}} (j : Y ⟶ X), (K.map (pb j)).ShortExact →
      (pb j).map (kernel.ι K.g ≫ cokernel.π K.f) = 0 := fun j hj => by
    rw [Functor.map_comp]
    exact hj.exact.comp_eq_zero (by rw [ShortComplex.map_g, ← Functor.map_comp, kernel.condition, Functor.map_zero])
      (by rw [ShortComplex.map_f, ← Functor.map_comp, cokernel.condition, Functor.map_zero])
  exact ShortComplex.ShortExact.mk'
    ((ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero K).2 (z _ (ex a h) fun i => ex _ (h' i)))
    (Preadditive.mono_of_cancel_zero _ fun g e => z _ (m a h g e) fun i => m _ (h' i) g e)
    (Preadditive.epi_of_cancel_zero _ fun g e => z _ (ep a h g e) fun i => ep _ (h' i) g e)
end GlobalTheory.TwoSeq
