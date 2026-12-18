-- Prove2me | solution 1 for GlobalTheory.LocTypeDiffs.big_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T03:32:49.609761+00:00
-- url     : https://prove2.me/submissions/eb81a083-e318-40bf-bd6f-31b665ca7b20

import Mathlib
import Definitions.hex_74.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLocType
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_ec.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzFinitePureTensors
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_64.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaLatticeSum
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_00.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelCoinvariantStatement
import Definitions.hex_5c.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelDecayStatement
import Definitions.hex_59.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodPlaceInducedIntertwinerExistsStatement
import Definitions.hex_3d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralLinearStatement
import Definitions.hex_fc.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFactorizationAwayBaseStatement
import Definitions.hex_bf.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFactorizationBasePlaceStatement
import Definitions.hex_03.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantLocalFunctionalUniqueStatement
import Definitions.hex_46.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSchwartzStableUnderW
import Definitions.hex_60.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedLocalRealPlaceScaling
import Theorems.hex_95.hex_27.Thm_GlobalTheory_LocTypeDiffs_mem_imgSpan
import Theorems.hex_1e.hex_cf.Thm_GlobalTheory_LocTypeDiffs_I_right
import Theorems.hex_d2.hex_9b.Thm_GlobalTheory_LocTypeDiffs_exists_linear_I
import Theorems.hex_3e.hex_71.Thm_GlobalTheory_LocTypeDiffs_one_mem_UAt
import Theorems.hex_a3.hex_c7.Thm_GlobalTheory_LocTypeDiffs_exists_sum_tens
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_62.hex_16.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_sum
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_9f.hex_89.Thm_Formalism_FourierDecayAlt_P_Ux11_loc
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_69.hex_1c.Thm_Formalism_L2_Host_Frame_exists
import Theorems.hex_e8.hex_68.Thm_Formalism_L2_Host_HostTied_exists
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_10.hex_15.Thm_Formalism_L2_SG_Pf_unitaryCongruence_pres
import Theorems.hex_cd.hex_83.Thm_Formalism_MainNotions_OnePlaceEstimates_GridOK_exists
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_b2.hex_db.Thm_GlobalTheory_Core_Rk_MITower_ker
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_a8.hex_92.Thm_GlobalTheory_DoublingEv_IsTame_comp
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_43.Thm_GlobalTheory_KSplit_one_mem_UAt
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_9a.hex_c7.Thm_GlobalTheory_LocalUnitSubgroupClosure_one_mem_UAt
import Theorems.hex_8c.hex_98.Thm_GlobalTheory_LocalUnitSubgroupClosure_pres
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_5c.hex_cd.Thm_GlobalTheory_NormSum_Pair_eqv
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_7e.hex_62.Thm_GlobalTheory_SecRingIso_FnCorresp_exists
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_92.hex_d0.Thm_GlobalTheory_T_theta_action_exists
import Theorems.hex_12.hex_6c.Thm_GlobalTheory_T_theta_kernel_decay
import Theorems.hex_56.hex_ee.Thm_GlobalTheory_ThK_Inhab_pairV
import Theorems.hex_f9.hex_7f.Thm_GlobalTheory_ThetaIntegralInv_integral_translate
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_91.hex_a7.Thm_GlobalTheory_WeilLinA_one_mem_UAt
import Theorems.hex_08.hex_d0.Thm_GlobalTheory_WeilM_IsUWeilPair_isUSplitting
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.LocTypeGood
noncomputable section
open GlobalTheory GlobalTheory.LocTypeDiffs
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {B : Base F E} {a a' : ℕ} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
  {R : RealMaps F a a'} {Rf : FinMaps F a a'} {v : Pl F} {Γ V : Type} [Group Γ] [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.LocTypeDiffs
theorem _root_.solution (hK : KP) (hT : IsTriple B G X om om') (π : Representation ℂ Γ V) (j : Γ →* UA σ G.W.J)
    (P : ((Fin a × Fin (a + a') → Fv F v) → ℂ) →ₗ[ℂ] V) (d : Γ) (loc : ∀ g, j g ∈ UAt σ G.W (evFin F v))
    (onto : ∀ f, ∃ φ ∈ SB (Fin a × Fin (a + a') → Fv F v), P φ = f)
    (ker : ∀ φ ∈ SB (Fin a × Fin (a + a') → Fv F v), P φ = 0 → φ ∈ augAt om v)
    (eqv : ∀ g, ∀ φ ∈ SB (Fin a × Fin (a + a') → Fv F v), ∀ φ₁ ∈ SB (Fin a × Fin (a + a') → Fv F v),
      Acts (evFin F v) (om (1, j g)) φ φ₁ → P φ₁ = π (d⁻¹ * g * d) (P φ)) :
    ∀ Ψ ∈ schA F (Fin a × Fin (a + a')), G.M.I om Ψ ∈ imgSpan π ((GlobalTheory.PRep.rightReg ℂ (UA σ G.W.J) ℂ).comp j) := by
  intro Ψ hΨ
  have hp := GlobalTheory.ThK.Inhab.pairV hT
  have hAE := (GlobalTheory.T.theta_action_exists hK.base F E σ B _ _ _ _ _ _ _ om _ _ _ _ hp v).1 1 (one_mem_UAt v)
  obtain ⟨ℓ, hℓ⟩ := exists_linear_I G.M om (fun x Φ h => hp.weil.isUSplitting.pres x Φ h) _ le_rfl
    (GlobalTheory.T.theta_kernel_decay hK F E σ B a a' G X om om' hT).1
  obtain ⟨m, ψ, r, hψ, hr, rfl⟩ := exists_sum_tens v Ψ hΨ
  rw [← hℓ _ hΨ, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  have hL : ∀ φ ∈ SB (Fin a × Fin (a + a') → Fv F v), (ℓ ∘ₗ tensAt v (r i)) φ = G.M.I om (tens (evFin F v) φ (r i)) :=
    fun φ h => hℓ _ (hr i φ h).2
  refine mem_imgSpan π _ (SB _) P (ℓ ∘ₗ tensAt v (r i)) d onto (fun φ h h0 => ?_) (fun g φ h => ?_) _ (hψ i)
  · have hle : augAt om v ≤ LinearMap.ker (ℓ ∘ₗ tensAt v (r i)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨g', hg', φ, hφ, φ₁, hφ₁, hA, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero, hL _ hφ₁, hL _ hφ, ← hA (r i) (hr i φ hφ),
        GlobalTheory.ThetaIntegralInv.integral_translate hK.base hp g' _ (hr i φ hφ).2]
    exact hle (ker φ h h0)
  · obtain ⟨φ₁, h₁, hA⟩ := (hAE (j g) (loc g) φ h).exists
    refine ⟨φ₁, h₁, eqv g φ h φ₁ h₁ hA, ?_⟩
    rw [hL _ h₁, hL _ h, ← hA (r i) (hr i φ h), I_right]
    rfl
end GlobalTheory.LocTypeDiffs
