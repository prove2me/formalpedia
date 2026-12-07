-- Prove2me | solution 1 for GlobalTheory.T.isotropic_plane_constant_term_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:40:16.917491+00:00
-- url     : https://prove2.me/submissions/c33a04d5-a965-454c-afae-07375430f416

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_96.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsLeSup
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_c3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevSplitOf
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_09.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicConstantTermParabolic
import Definitions.hex_9a.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentQuotientUnitVolumeStatement
import Definitions.hex_ea.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalCompactInvariantFunction
import Definitions.hex_f3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureFundDomLtTopSmul
import Definitions.hex_c9.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicPlaneConstantTermFormula
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_4b.hex_cf.Thm_GlobalTheory_Chamber_IsOrth_mono
import Theorems.hex_c4.hex_fd.Thm_GlobalTheory_Chamber_IsPar_mono
import Theorems.hex_4a.hex_68.Thm_GlobalTheory_Cont_IsMerExt_mono
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_70.hex_5d.Thm_GlobalTheory_Cusp_IsoFlag_mem_unip_iff
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_GKModule_IsAdmissibleSub_mono
import Theorems.hex_a1.hex_00.Thm_GlobalTheory_Grow_IsQuotIntL1_left
import Theorems.hex_f7.hex_18.Thm_GlobalTheory_Grow_ModGrowthExp_mono
import Theorems.hex_83.hex_27.Thm_GlobalTheory_Grow_RapidDec_left
import Theorems.hex_b6.hex_55.Thm_GlobalTheory_HilbertRecip_Over_mono
import Theorems.hex_21.hex_0d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ShiftMapsUpDown_IsVacuum_mono
import Theorems.hex_57.hex_8a.Thm_GlobalTheory_IsoPlaneProj_det_ne_zero_of_cartan
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_ad.hex_6e.Thm_GlobalTheory_SgInf_Decay_mono
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_c3.hex_48.Thm_GlobalTheory_T_unipotent_quotient_unit_volume
import Theorems.hex_73.hex_04.Thm_GlobalTheory_ThKOrthVInt_isHermND_smul_of_skew
import Theorems.hex_65.hex_b9.Thm_GlobalTheory_TorFinIso_setIntegral_unip_eq_constTerm_iso
import Theorems.hex_51.hex_ad.Thm_GlobalTheory_TorFin_IsIntMod_mono
import Theorems.hex_62.hex_05.Thm_GlobalTheory_UAut_ConstAut_isAutOn_constTerm
import Theorems.hex_44.hex_26.Thm_GlobalTheory_UAut_isAut_iff_isAutOn
import Theorems.hex_97.hex_b0.Thm_GlobalTheory_UAut_unipFlag_const
import Theorems.hex_9d.hex_9a.Thm_GlobalTheory_UnipCocptForm_isIsoCols_smul_map_of_isotropic_pair
import Theorems.hex_58.hex_b3.Thm_GlobalTheory_UnipCocptForm_mem_unip_iff
import Theorems.hex_18.hex_08.Thm_GlobalTheory_UnipMem_mem_unip_iff
import Theorems.hex_35.hex_d3.Thm_P2M_GlobalTheory_Grow_ModGrowth__left_ad4ff7802fa8
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ContDiff
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
open GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (hσ : ∀ x, σ (σ x) = x) (B : Base F E), B.IsGood σ →
    ∀ (n n₁ : ℕ) (Y : Spc F E n) (Y₁ : Spc F E n₁) (P : Plane E n n₁), (∀ i j, σ (Y.J j i) = -Y.J i j) →
      IsIsoPlane σ B P Y Y₁ →
      ∀ (c : E) (hc : c ≠ 0), σ c = -c →
      ∀ (χa χb : Chr F E) (za zb : ℝ) (f : UA σ Y.J → ℂ),
      (∀ K : Subgroup (GAd σ (c • Y.J.map σ)), (∀ x ∈ K, (toGAd hσ Y.J hc).symm x ∈ KInf σ Y B.emb) →
        IsAut σ (c • Y.J.map σ) K (fun x => f ((toGAd hσ Y.J hc).symm x))) →
      ∀ fa fb : UA σ Y.J → ℂ, SplitZ Y₁ P χa χb za zb f fa fb →
      ∀ K : Subgroup (GAd σ (c • Y.J.map σ)), (∀ x ∈ K, (toGAd hσ Y.J hc).symm x ∈ KInf σ Y B.emb) →
        IsAutOn σ (c • Y.J.map σ) ((unip σ Y P).map (toGAd hσ Y.J hc).toMonoidHom) K (fun x => (fa + fb) ((toGAd hσ Y.J hc).symm x)) := by
  intro F E _ _ _ _ _ σ hσ B hB n n₁ Y Y₁ P hsk hP c hc hcs χa χb za zb f hf fa fb hsplit K hK
  have hcm := hB.cm
  set C : Matrix (Fin n) (Fin 1) E := Matrix.of fun i (_ : Fin 1) => P.x i with hCdef
  have hd : Y.J.det ≠ 0 := GlobalTheory.IsoPlaneProj.det_ne_zero_of_cartan B Y hP.2.2.2.2.2.2.1
  have hd₁ : Y₁.J.det ≠ 0 := GlobalTheory.IsoPlaneProj.det_ne_zero_of_cartan B Y₁ hP.2.2.2.2.2.2.2.cartan
  have hJ : IsHermND σ (c • Y.J.map σ) := GlobalTheory.ThKOrthVInt.isHermND_smul_of_skew hσ hsk hd hc hcs
  have hC := GlobalTheory.UnipCocptForm.isIsoCols_smul_map_of_isotropic_pair σ Y.J P.x P.y hP.2.1 hP.2.2.2.1 hσ c
  have hA := hf K hK
  obtain ⟨cc, hcc, -⟩ := existsUnique_isConstTerm hcm hJ hC (isAut_iff_isAutOn.1 hA).left
  have haut := (GlobalTheory.UAut.ConstAut.isAutOn_constTerm F E σ hcm _ _ hJ 1 _ (fun _ => 0) hC _ K _ cc inf_le_left (isAut_iff_isAutOn.1 hA)
    (isConstTerm_iff_unipFlag.1 hcc)).1
  obtain ⟨μ, 𝓕, hμ, h𝓕, h1⟩ := GlobalTheory.T.unipotent_quotient_unit_volume F E σ B hB n n₁ Y Y₁ P hsk hP
  have heq : cc = fun x => (fa + fb) ((toGAd hσ Y.J hc).symm x) := by
    funext x
    have h2 := GlobalTheory.TorFinIso.setIntegral_unip_eq_constTerm_iso σ B Y Y₁ P hsk hP hσ c hc f μ 𝓕 h𝓕 h1 cc hcc
      ((toGAd hσ Y.J hc).symm x)
    rw [MulEquiv.apply_symm_apply] at h2
    rw [← h2, hsplit.1 μ 𝓕 hμ h𝓕 h1]
  have hmem : ∀ g : UA σ Y.J, g ∈ unip σ Y P ↔ toGAd hσ Y.J hc g ∈ unipRad σ (c • Y.J.map σ) C := fun g =>
    GlobalTheory.UnipCocptForm.mem_unip_iff σ hσ Y Y₁.J P hsk hP.1 hP.2.1 hP.2.2.1 hP.2.2.2.1 hP.2.2.2.2.1 hP.2.2.2.2.2.1 hd₁ c hc g
  rw [heq] at haut
  refine haut.mono ?_ le_rfl
  rintro _ ⟨g, hg, rfl⟩
  refine Subgroup.mem_sup_left ?_
  rw [unipFlag_const]
  exact (hmem g).1 hg
end _root_.GlobalTheory.T
