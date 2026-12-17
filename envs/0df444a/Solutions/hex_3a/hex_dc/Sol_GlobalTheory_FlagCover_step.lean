-- Prove2me | solution 1 for GlobalTheory.FlagCover.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:26:25.601504+00:00
-- url     : https://prove2.me/submissions/a9d4ac47-e6f8-4fa3-b35d-cdba4f1ee53b

import Mathlib
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
import Definitions.hex_40.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackPreservesLineBundleFlag
import Definitions.hex_e9.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSubbundleKernelOfLocallyPrincipal
import Definitions.hex_b4.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsImagePrincipalOfEffCartier
import Definitions.hex_84.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericPointNotMemSupportCokernelOfNeZero
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_31.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorBundleSurfaceNonzeroLineQuotientStatement
import Definitions.hex_d8.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurfaceAlterationEffectiveCartierStatement
import Definitions.hex_c0.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenFiniteCompDegreeMulStatement
import Definitions.hex_94.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveSurfaceFlagCoverExists
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_91.hex_c3.Thm_GlobalTheory_ArcQ_ThMul_refl
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_df.hex_e6.Thm_GlobalTheory_FrameGen_Rel_refl
import Theorems.hex_d1.hex_18.Thm_GlobalTheory_FramedBaseChange_refl
import Theorems.hex_7a.hex_d4.Thm_GlobalTheory_HermLB_Isometric_refl
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_92.hex_61.Thm_GlobalTheory_LocalQuad_HermClass_Congr_refl
import Theorems.hex_ba.hex_90.Thm_GlobalTheory_PolFibre_refl
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_58.hex_a1.Thm_GlobalTheory_T_surface_alteration_effective_cartier
import Theorems.hex_08.hex_f5.Thm_GlobalTheory_T_vector_bundle_surface_nonzero_line_quotient
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_61.hex_cb.Thm_GlobalTheory_UU_PullB_refl
import Theorems.hex_48.hex_3e.Thm_GlobalTheory_VB_IsVB_isFiniteQC
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_23.hex_f3.Thm_GlobalTheory_VB_exists_image_principal_of_effCartier
import Theorems.hex_d4.hex_92.Thm_GlobalTheory_VB_genRank_shortExact
import Theorems.hex_c3.hex_aa.Thm_GlobalTheory_VB_genericPoint_notMem_support_cokernel_of_ne_zero
import Theorems.hex_d0.hex_38.Thm_GlobalTheory_VB_isSubbundle_kernel_of_locally_principal
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_7d.hex_23.Thm_GlobalTheory_Vert_VertDiv_IsIsom_refl
import Theorems.hex_30.hex_56.Thm_GlobalTheory_ZM_TMap_refl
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
import Theorems.hex_b3.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hsub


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (toMod)
open GlobalTheory.VB
open GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
open GlobalTheory
open GlobalTheory GlobalTheory.FlagCover
namespace GlobalTheory.FlagCover
theorem _root_.solution (k : Type) [Field k] (T : Scheme.{0}) [Algebra k Γ(T, ⊤)] [IsIntegral T] (hT : IsProjSurface k T)
    (E : T.Modules) (r : ℕ) (hE : IsVB E (r + 1)) :
    ∃ (T' : Scheme.{0}) (_ : Algebra k Γ(T', ⊤)) (_ : IsIntegral T') (ρ : T' ⟶ T)
        (S : ShortComplex T'.Modules) (L : LB T'), IsProjSurface k T' ∧ ρ ≫ strHom k T = strHom k T' ∧
          IsGenFinite ρ 1 ∧ S.ShortExact ∧ Nonempty (S.X₂ ≅ (Scheme.Modules.pullback ρ).obj E) ∧ L.IsLB ∧
            Nonempty (S.X₃ ≅ toMod L) ∧ IsVB S.X₁ r := by
  obtain ⟨M, φ, hM, hφ⟩ := GlobalTheory.T.vector_bundle_surface_nonzero_line_quotient k T hT E r hE
  have := hE.isFiniteQC
  have := hM.isFiniteQC
  obtain ⟨T', _, _, ρ, hT', hc, hd, hC⟩ := GlobalTheory.T.surface_alteration_effective_cartier k T hT (QCoh.annihilatorSheaf (cokernel φ))
    fun h => VB.genericPoint_notMem_support_cokernel_of_ne_zero T E M φ hM hφ
      ((QCoh.coe_support_annihilatorSheaf _).le h)
  obtain ⟨hsub, hK⟩ := VB.isSubbundle_kernel_of_locally_principal T' _ _ ((Scheme.Modules.pullback ρ).map φ) r
    (hE.pullback ρ) (hM.pullback ρ) (VB.exists_image_principal_of_effCartier T T' ρ E M φ _ hE hM hC)
  let S : ShortComplex T'.Modules :=
    ShortComplex.mk _ _ (cokernel.condition (kernel.ι ((Scheme.Modules.pullback ρ).map φ)))
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel _ }
  obtain ⟨s, h₃⟩ := hsub.isVB_cokernel
  have h₂ : IsVB S.X₂ (r + 1) := hE.pullback ρ
  have h₃' : IsVB S.X₃ s := h₃
  have hs : s = 1 := by
    have := h₂.isFiniteQC
    have g := genRank_shortExact hS
    rw [(show IsVB S.X₁ r from hK).genRank_eq, h₂.genRank_eq, h₃'.genRank_eq] at g
    omega
  subst hs
  exact ⟨T', inferInstance, inferInstance, ρ, S, det S.X₃ 1, hT', hc, hd, hS, ⟨Iso.refl _⟩, h₃'.isLB_det,
    ⟨h₃'.isoDet⟩, hK⟩
end GlobalTheory.FlagCover
