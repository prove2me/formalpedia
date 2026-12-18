-- Prove2me | Definitions.hex_7b.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardTorsionKilledByIdealCharZero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardTorsionKilledByIdealCharZero
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T04:20:07.842287+00:00
-- url     : https://prove2.me/theorems/7b743680-3ce4-56a8-95fa-c35f7729fa12
-- title:
--   Card Torsion Killed By Ideal Char Zero
-- statement:
--   Definitions and structural lemmas for Card Torsion Killed By Ideal Char Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardTorsionKilledByIdealCharZero.lean

import Mathlib
import Definitions.hex_90.hex_80.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsTjCorrDiagModel
import Definitions.hex_f2.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsEtLevOver
import Definitions.hex_1f.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EpsZeroPtEpsScalePt
import Definitions.hex_84.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardTorsionBySetPowOfDivisibleNumberField
import Definitions.hex_d9.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowEqOfIsAlgClosed
import Definitions.hex_4f.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RemainderTermSummable
import Definitions.hex_33.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeCardKernelEqNormPowStatement
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_79.hex_87.Thm_GlobalTheory_AffineThickening_Lifts_sub_zero
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_59.hex_83.Thm_GlobalTheory_ConeSq_add_mem
import Theorems.hex_cb.hex_df.Thm_GlobalTheory_CurveRootGeometry_DegRel_trans
import Theorems.hex_53.hex_d2.Thm_GlobalTheory_FlagLocal_Same_trans
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_Forms_IsBalanced_smul_smul
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_83.hex_0a.Thm_GlobalTheory_LocM_SameFlag_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_b7.hex_a5.Thm_GlobalTheory_PolFan_Subordinate_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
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
import Theorems.hex_20.hex_77.Thm_P2M_UpperTheory_Reformulated_B_FiniteTypeDescent_main__3dbb7f300c14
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
import Theorems.hex_1b.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_add_mem
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.ES
noncomputable section
namespace GlobalTheory.UPel.HT.ES.CharZeroCount
section Alg
variable (F : Type) [Field F] [NumberField F] (M : Type) [AddCommGroup M] [Module (𝓞 F) M] (h : ℕ)
omit [NumberField F] in
theorem smul_mem_torsion_left {x y : Ideal (𝓞 F)} {b : 𝓞 F} (hb : b ∈ y) {m : M}
    (hm : m ∈ Submodule.torsionBySet (𝓞 F) M ((x * y : Ideal (𝓞 F)) : Set (𝓞 F))) :
    b • m ∈ Submodule.torsionBySet (𝓞 F) M (x : Set (𝓞 F)) := by
  rw [Submodule.mem_torsionBySet_iff] at hm ⊢
  intro r
  rw [smul_smul]
  exact hm ⟨(r : 𝓞 F) * b, Ideal.mul_mem_mul r.2 hb⟩
omit [NumberField F] in
theorem mem_torsion_mul {x y : Ideal (𝓞 F)} {m : M}
    (hm : m ∈ Submodule.torsionBySet (𝓞 F) M (x : Set (𝓞 F))) :
    m ∈ Submodule.torsionBySet (𝓞 F) M ((x * y : Ideal (𝓞 F)) : Set (𝓞 F)) :=
  Submodule.torsionBySet_le_torsionBySet_of_subset (Ideal.mul_le_inf.trans inf_le_left) hm
def torsionMulEquiv {x y : Ideal (𝓞 F)} {a b : 𝓞 F} (ha : a ∈ x) (hb : b ∈ y) (hab : a + b = 1) :
    Submodule.torsionBySet (𝓞 F) M ((x * y : Ideal (𝓞 F)) : Set (𝓞 F)) ≃
      Submodule.torsionBySet (𝓞 F) M (x : Set (𝓞 F)) × Submodule.torsionBySet (𝓞 F) M (y : Set (𝓞 F)) where
  toFun m := (⟨b • (m : M), smul_mem_torsion_left F M hb m.2⟩,
    ⟨a • (m : M), smul_mem_torsion_left F M ha (by rw [mul_comm]; exact m.2)⟩)
  invFun uv := ⟨(uv.1 : M) + uv.2, Submodule.add_mem _ (mem_torsion_mul F M uv.1.2)
    (by rw [mul_comm]; exact mem_torsion_mul F M uv.2.2)⟩
  left_inv m := by
    apply Subtype.ext
    show b • (m : M) + a • (m : M) = m
    rw [← add_smul, add_comm, hab, one_smul]
  right_inv uv := by
    have hu : a • (uv.1 : M) = 0 := (Submodule.mem_torsionBySet_iff _ _).1 uv.1.2 ⟨a, ha⟩
    have hv : b • (uv.2 : M) = 0 := (Submodule.mem_torsionBySet_iff _ _).1 uv.2.2 ⟨b, hb⟩
    have hb' : b = 1 - a := by rw [← hab]; ring
    have ha' : a = 1 - b := by rw [← hab]; ring
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · show b • ((uv.1 : M) + uv.2) = uv.1
      rw [smul_add, hv, add_zero, hb', sub_smul, one_smul, hu, sub_zero]
    · show a • ((uv.1 : M) + uv.2) = uv.2
      rw [smul_add, hu, zero_add, ha', sub_smul, one_smul, hv, sub_zero]
variable {F M h}
end Alg
end GlobalTheory.UPel.HT.ES.CharZeroCount
noncomputable section
namespace GlobalTheory.UPel.HT.ES.CharZeroCount
open GlobalTheory.TanPtMod
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {R : Type} [CommRing R] {b : Base D R} {N : ℕ} {S : Scheme.{0}}
  {s : S ⟶ Sp R}
end GlobalTheory.UPel.HT.ES.CharZeroCount
namespace GlobalTheory.UPel.HT.ES.CharZeroCount
end GlobalTheory.UPel.HT.ES.CharZeroCount


