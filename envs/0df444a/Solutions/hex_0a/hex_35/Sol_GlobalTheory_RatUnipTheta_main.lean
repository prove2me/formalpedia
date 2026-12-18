-- Prove2me | solution 1 for GlobalTheory.RatUnipTheta.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-17T23:55:07.332057+00:00
-- url     : https://prove2.me/submissions/841d38f1-9b9b-4a2b-9fa7-b4097fd770f1

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_62.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationMapAdaptedPlaneContinuous
import Definitions.hex_d0.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairPlaneDescentFirstStatement
import Definitions.hex_44.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairPlaneDescentEleventh
import Theorems.hex_ae.hex_4e.Thm_GlobalTheory_RatUnipTheta_conj_conj
import Theorems.hex_30.hex_1e.Thm_GlobalTheory_RatUnipTheta_exists_decomp
import Theorems.hex_c7.hex_7a.Thm_GlobalTheory_RatUnipTheta_exists_mat_of_mem_ratU
import Theorems.hex_02.hex_b9.Thm_GlobalTheory_RatUnipTheta_unitary_of_incM
import Theorems.hex_e0.hex_84.Thm_GlobalTheory_RatUnipTheta_fix_of_incM
import Theorems.hex_f4.hex_98.Thm_GlobalTheory_RatUnipTheta_mulVec_x_of_mem_unip
import Theorems.hex_6d.hex_86.Thm_GlobalTheory_RatUnipTheta_form_fix
import Theorems.hex_41.hex_2c.Thm_GlobalTheory_RatUnipTheta_vecMulVec_mulVec
import Theorems.hex_4b.hex_b3.Thm_P2M_GlobalTheory_RatUnipTheta_smul_vecMulVec__f6d0b02a1c8b
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_54.hex_a6.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_good
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_d4.hex_ce.Thm_Formalism_L2_Pj_conj_conj
import Theorems.hex_c4.hex_9d.Thm_Formalism_MainNotions_UnusedSlot33_HK_conj_conj
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_63.hex_b8.Thm_GlobalTheory_BesselChar_Unip_inv
import Theorems.hex_1e.hex_60.Thm_GlobalTheory_BigNZ_Fam_std
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_c5.hex_be.Thm_GlobalTheory_CoverDS_exists_decomp
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_1c.hex_16.Thm_GlobalTheory_DoubleCosetComm_InDC_inv
import Theorems.hex_0e.hex_75.Thm_GlobalTheory_FinWeil_GamAlg_conj_conj
import Theorems.hex_8e.hex_b8.Thm_GlobalTheory_FixedPrimeNorm_conj_conj
import Theorems.hex_e6.hex_42.Thm_GlobalTheory_GaugeEx_HermMod_conj_conj
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_HeckeGal_IsLAdicOf_inv
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_28.hex_31.Thm_GlobalTheory_HeisSchA_rho_mem_schA
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_8a.hex_97.Thm_GlobalTheory_HomDual_conj_conj
import Theorems.hex_90.hex_8b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnitaryHeckeCharacterIdele_conj_conj
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_08.hex_38.Thm_GlobalTheory_InertSign_conj_conj
import Theorems.hex_41.hex_87.Thm_GlobalTheory_InfAdeleCM_exists_decomp
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_2a.hex_e6.Thm_GlobalTheory_LFun_UnrAt_inv
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_inv
import Theorems.hex_44.hex_2b.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_inv
import Theorems.hex_c5.hex_c0.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_inv
import Theorems.hex_fa.hex_0b.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_inv
import Theorems.hex_13.hex_f1.Thm_GlobalTheory_Mem_EtaExt_conj_conj
import Theorems.hex_e3.hex_f5.Thm_GlobalTheory_Mem_InfGroup_conj_conj
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_c2.hex_eb.Thm_GlobalTheory_NormSum_VacMove_conj_conj
import Theorems.hex_9f.hex_4b.Thm_GlobalTheory_Orb_IsGroupCoord_inv_mem
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_71.hex_94.Thm_GlobalTheory_Phase_IsMu_inv
import Theorems.hex_44.hex_c2.Thm_GlobalTheory_Phase_Ph_inv
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_ab.hex_b5.Thm_GlobalTheory_QNorm_IsQuad_conj_conj
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_a7.hex_3a.Thm_GlobalTheory_RatRow_conj_conj
import Theorems.hex_8c.hex_41.Thm_GlobalTheory_RealPar_KStabLie_exists_decomp
import Theorems.hex_61.hex_a1.Thm_GlobalTheory_RealWeil_Sm_good
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_26.hex_9e.Thm_GlobalTheory_SplitFlip_IsCoeffRing_inv
import Theorems.hex_d1.hex_14.Thm_GlobalTheory_SplitFlip_IsRightTranslationIsometric_inv
import Theorems.hex_2e.hex_43.Thm_GlobalTheory_SplitHecke_GInt_inv
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_6f.hex_09.Thm_GlobalTheory_StepLaw_ResAt_inv
import Theorems.hex_c8.hex_62.Thm_GlobalTheory_StepLaw_UnrOff_inv
import Theorems.hex_8c.hex_78.Thm_GlobalTheory_T_seesaw_pair_plane_descent_first
import Theorems.hex_aa.hex_56.Thm_GlobalTheory_ThetaExpandInv_incM_vecMulVec
import Theorems.hex_b2.hex_ff.Thm_GlobalTheory_ThetaExpandInv_rho_rat_rho_rat
import Theorems.hex_a5.hex_65.Thm_GlobalTheory_ThetaExpandInv_thetaSum_rho_rat
import Theorems.hex_56.hex_58.Thm_GlobalTheory_ThetaUnfold_unfold
import Theorems.hex_84.hex_10.Thm_GlobalTheory_TraceDualFamily_conj_conj
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_d5.hex_9c.Thm_GlobalTheory_VacUnique_exists_decomp
import Theorems.hex_08.hex_d0.Thm_GlobalTheory_WeilM_IsUWeilPair_isUSplitting
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_96.hex_ae.Thm_P2M_GlobalTheory_FinWeilO_IsLatRep_Heisenberg__2f799c0405e1
import Theorems.hex_f3.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_TraceIntegralBasis_conj_conj
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.RatUnipTheta
namespace GlobalTheory.RatUnipTheta
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (n d : ℕ) (X : Spc F E n) (W : Spc F E d) (M : Model σ X W) (χX χW : Chr F E) (om : Rep σ X W) (r s r' s' : ℕ),
    IsPair B M χX χW om r s r' s' →
    ∀ (d₁ : ℕ) (W₁ : Spc F E d₁) (H' : Plane E d d₁) (i₀ i₁ : ℕ), H'.IsAdapted σ B W W₁ i₀ i₁ →
    ∀ (d₂ : ℕ) (H : Plane E n d₂), (d₂ + 2 = n ∧ form σ X.J H.x H.x = 0 ∧ form σ X.J H.y H.y = 0 ∧ form σ X.J H.x H.y = 1 ∧
        (∀ u, form σ X.J (H.ι *ᵥ u) H.x = 0 ∧ form σ X.J (H.ι *ᵥ u) H.y = 0) ∧ Function.Injective H.ι.mulVec) →
    ∀ (V₁ : Spc F E d₂) (M₁ : Model σ V₁ W) (e : Fn F n d →ₗ[ℂ] Fn F d₂ d),
      V₁.J = H.ιᵀ * X.J * H.ι.map σ → M₁.IsGood B.ψ → IsEv B M M₁ H.ι 1 {u | ∃ z, u = Matrix.vecMulVec (incV F H.x) z} e →
    ∀ γ ∈ ratU σ X.J, γ ∈ unip σ X H → ∀ Ψ ∈ schA F (Fin n × Fin d), ∀ w : Fin d → E,
      ‖thetaSum F (e (M.co.rho B.ψ (Matrix.vecMulVec (incV F H.y) (incV F w)) (om (γ, 1) Ψ)))‖ = ‖thetaSum F (e (M.co.rho B.ψ (Matrix.vecMulVec (incV F H.y) (incV F w)) (Ψ)))‖ := by
  intro hKP F E _ _ _ _ _ σ B n d X W M χX χW om r s r' s' hP d₁ W₁ H' i₀ i₁ hH' d₂ H hgeo V₁ M₁ e hV hM₁ hev
    γ hγ hγu Ψ hΨ w
  obtain ⟨hn, hxx, hyy, hxy, horth, hinj⟩ := hgeo
  have hψ : IsStd B.ψ := hP.base.std
  have hM : M.IsGood B.ψ := hP.good
  have hσ : ∀ x, σ (σ x) = x := conj_conj hP.base.cm
  obtain ⟨h0, hh0⟩ := exists_mat_of_mem_ratU ((ratU σ X.J).inv_mem hγ)
  have hunit := unitary_of_incM γ⁻¹ h0 hh0
  have hfix : h0 *ᵥ H.x = H.x :=
    fix_of_incM γ⁻¹ h0 hh0 H.x (mulVec_x_of_mem_unip ((unip σ X H).inv_mem hγu))
  have hr : form σ X.J (h0 *ᵥ H.y - H.y) H.x = 0 := by
    have := form_fix X.J h0 hunit H.x H.y hfix
    unfold form at this ⊢
    rw [sub_dotProduct, this, sub_self]
  obtain ⟨c, v, hcv⟩ := exists_decomp X.J hP.herm.herm hσ H.x H.y H.ι hn hxx hyy hxy horth hinj _ hr
  have hsplit : h0 *ᵥ H.y = H.y + (c • H.x + H.ι *ᵥ v) := by rw [← hcv]; abel
  have hY : Matrix.vecMulVec (incV F H.y) (incV F w) = incM F (Matrix.vecMulVec H.y w) :=
    (GlobalTheory.ThetaExpandInv.incM_vecMulVec _ _).symm
  have hact : actAB (cA σ) (γ, (1 : UA σ W.J)) (incM F (Matrix.vecMulVec (h0 *ᵥ H.y) w)) =
      incM F (Matrix.vecMulVec H.y w) := by
    show mat γ * incM F (Matrix.vecMulVec (h0 *ᵥ H.y) w) * (mat (1 : UA σ W.J))ᵀ = _
    rw [vecMulVec_mulVec, incM, Matrix.map_mul, ← incM, ← incM, ← hh0, ← Matrix.mul_assoc,
      show mat γ * mat γ⁻¹ = mat (γ * γ⁻¹) from rfl, mul_inv_cancel]
    show (1 : Matrix (Fin n) (Fin n) (AE F E)) * _ * (1 : Matrix (Fin d) (Fin d) (AE F E))ᵀ = _
    rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  have hS := IsUWeilPair.isUSplitting hP.weil
  have himpl := hS.impl (γ, 1) (incM F (Matrix.vecMulVec (h0 *ᵥ H.y) w)) Ψ hΨ
  rw [hact] at himpl
  have hmem : ∀ u, ∀ Φ ∈ schA F (Fin n × Fin d), M.co.rho B.ψ u Φ ∈ schA F (Fin n × Fin d) :=
    fun u Φ hΦ => GlobalTheory.HeisSchA.rho_mem_schA M B.ψ hψ u Φ hΦ
  rw [hY, ← himpl, GlobalTheory.T.seesaw_pair_plane_descent_first hKP F E σ B n d X W M χX χW om r s r' s' hP d₁ W₁ H' i₀ i₁ hH' d₂ H
    ⟨hn, hxx, hyy, hxy, horth, hinj⟩ V₁ M₁ e hV hM₁ hev γ hγu _ (hmem _ Ψ hΨ)]
  congr 1
  have hdec : Matrix.vecMulVec (h0 *ᵥ H.y) w =
      Matrix.vecMulVec (c • H.x) w + (Matrix.vecMulVec (H.ι *ᵥ v) w + Matrix.vecMulVec H.y w) := by
    rw [hsplit, Matrix.add_vecMulVec, Matrix.add_vecMulVec]; abel
  rw [hdec, ← GlobalTheory.ThetaExpandInv.rho_rat_rho_rat M hψ hM, ← GlobalTheory.ThetaExpandInv.rho_rat_rho_rat M hψ hM]
  have hC : incM F (Matrix.vecMulVec (c • H.x) w) ∈ {u | ∃ z, u = Matrix.vecMulVec (incV F H.x) z} :=
    ⟨incV F (c • w), by rw [smul_vecMulVec', GlobalTheory.ThetaExpandInv.incM_vecMulVec]⟩
  rw [hev.inv _ hC _ (hmem _ _ (hmem _ _ hΨ))]
  have hB : incM F (Matrix.vecMulVec (H.ι *ᵥ v) w) =
      incM F H.ι * incM F (Matrix.vecMulVec v w) * (incM F (1 : Matrix (Fin d) (Fin d) E))ᵀ := by
    have h1 : incM F (1 : Matrix (Fin d) (Fin d) E) = 1 := Matrix.map_one _ (map_zero _) (map_one _)
    rw [h1, Matrix.transpose_one, Matrix.mul_one, vecMulVec_mulVec]
    exact Matrix.map_mul
  rw [hB, hev.Heisenberg₂ _ _ (hmem _ _ hΨ), GlobalTheory.ThetaExpandInv.thetaSum_rho_rat M₁ hψ hM₁]
end GlobalTheory.RatUnipTheta
