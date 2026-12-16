-- Prove2me | Definitions.hex_9f.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDerivationFractionRingOfVectorField
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDerivationFractionRingOfVectorField
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T21:44:43.256715+00:00
-- url     : https://prove2.me/theorems/9f31d4e0-911c-5948-a1d6-2d8e946603f7
-- title:
--   Exists Derivation Fraction Ring Of Vector Field
-- statement:
--   Definitions and structural lemmas for Exists Derivation Fraction Ring Of Vector Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDerivationFractionRingOfVectorField.lean

import Mathlib
import Definitions.hex_23.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResV
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_3a.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsDerivationExtendOfFormallySmooth
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_aa.hex_1f.Thm_GlobalTheory_FlagBundle_Mat_inv_mul
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_bd.hex_10.Thm_GlobalTheory_Frames_Model_FrChg_isUnit
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_5e.hex_74.Thm_GlobalTheory_HolHom_valR_res
import Theorems.hex_cd.hex_46.Thm_GlobalTheory_IsInvariantSection_basicOpen_le
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_64.hex_59.Thm_GlobalTheory_KS_InvHom_inv_mul
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_0d.hex_d8.Thm_GlobalTheory_PerfectPairing_Val_isUnit
import Theorems.hex_88.hex_21.Thm_GlobalTheory_Points_valR_add
import Theorems.hex_b4.hex_79.Thm_GlobalTheory_Points_valR_neg
import Theorems.hex_e6.hex_66.Thm_GlobalTheory_Points_valR_one
import Theorems.hex_d1.hex_10.Thm_GlobalTheory_Points_valR_zero
import Theorems.hex_b7.hex_a5.Thm_GlobalTheory_PolFan_Subordinate_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_54.hex_13.Thm_GlobalTheory_ZH_CrdCalc_valR_mul
import Theorems.hex_97.hex_fb.Thm_GlobalTheory_ZH_CrdCalc_valR_res
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_10.hex_f4.Thm_GlobalTheory_top_le_preimage_inf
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
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.RigChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.GenDer
open GlobalTheory.Points
theorem top_le_preimage_inf {C : Type} [CommRing C] {X : Scheme.{0}} (x : Sp C ⟶ X) {U V : X.Opens}
    (hU : ⊤ ≤ x ⁻¹ᵁ U) (hV : ⊤ ≤ x ⁻¹ᵁ V) : ⊤ ≤ x ⁻¹ᵁ (U ⊓ V) :=
  fun _ hz => ⟨hU hz, hV hz⟩
section Field
variable {X : Scheme.{0}} {K : Type} [Field K] (ξ : Sp K ⟶ X) (W : X.Opens)
def valField (hW : ⊤ ≤ ξ ⁻¹ᵁ W) : Subfield K where
  carrier := {y | ∃ (O : X.Opens) (f : Γ(X, O)), O ≤ W ∧ ⊤ ≤ ξ ⁻¹ᵁ O ∧ valR ξ O f = y}
  zero_mem' := ⟨W, 0, le_rfl, hW, valR_zero ξ W hW⟩
  one_mem' := ⟨W, 1, le_rfl, hW, valR_one ξ W hW⟩
  add_mem' := by
    rintro _ _ ⟨O, f, hOW, hO, rfl⟩ ⟨O', f', -, hO', rfl⟩
    have h2 := top_le_preimage_inf ξ hO hO'
    refine ⟨O ⊓ O', resG X inf_le_left f + resG X inf_le_right f', inf_le_left.trans hOW, h2, ?_⟩
    rw [valR_add ξ _ h2, valR_res ξ _ h2, valR_res ξ _ h2]
  mul_mem' := by
    rintro _ _ ⟨O, f, hOW, hO, rfl⟩ ⟨O', f', -, hO', rfl⟩
    have h2 := top_le_preimage_inf ξ hO hO'
    refine ⟨O ⊓ O', resG X inf_le_left f * resG X inf_le_right f', inf_le_left.trans hOW, h2, ?_⟩
    rw [valR_mul ξ _ h2, valR_res ξ _ h2, valR_res ξ _ h2]
  neg_mem' := by
    rintro _ ⟨O, f, hOW, hO, rfl⟩
    exact ⟨O, -f, hOW, hO, valR_neg ξ O hO f⟩
  inv_mem' := by
    rintro _ ⟨O, f, hOW, hO, rfl⟩
    by_cases h0 : valR ξ O f = 0
    · rw [h0, inv_zero]; exact ⟨W, 0, le_rfl, hW, valR_zero ξ W hW⟩
    · have hB := (le_preimage_basicOpen_iff ξ hO f).mpr (Ne.isUnit h0)
      have hfu : IsUnit (resG X (X.basicOpen_le f) f) :=
        RingedSpace.isUnit_res_basicOpen X.toLocallyRingedSpace.toRingedSpace f
      obtain ⟨u, hu⟩ := hfu
      refine ⟨X.basicOpen f, ↑u⁻¹, (X.basicOpen_le f).trans hOW, hB, ?_⟩
      have : valR ξ (X.basicOpen f) (↑u⁻¹) * valR ξ O f = 1 := by
        rw [← valR_res ξ (X.basicOpen_le f) hB f, ← valR_mul ξ _ hB]
        change valR ξ (X.basicOpen f) (↑u⁻¹ * resG X (X.basicOpen_le f) f) = 1
        rw [← hu, Units.inv_mul, valR_one ξ _ hB]
      exact eq_inv_of_mul_eq_one_left this
variable {ξ W}
end Field
section Der
variable {X : Scheme.{0}} {K : Type} [Field K] (ξ : Sp K ⟶ X) (W : X.Opens)
theorem mem_valField_iff (hW : ⊤ ≤ ξ ⁻¹ᵁ W) (y : K) :
    y ∈ valField ξ W hW ↔ ∃ (O : X.Opens) (f : Γ(X, O)), O ≤ W ∧ ⊤ ≤ ξ ⁻¹ᵁ O ∧ valR ξ O f = y := Iff.rfl
def valDer (hW : ⊤ ≤ ξ ⁻¹ᵁ W) (d : Fld X) (y : valField ξ W hW) : K :=
  valR ξ (Classical.choose ((mem_valField_iff ξ W hW y).mp y.2))
    (d _ (Classical.choose (Classical.choose_spec ((mem_valField_iff ξ W hW y).mp y.2))))
variable {ξ W}
end Der
end GlobalTheory.GenDer


