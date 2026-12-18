-- Prove2me | solution 1 for GlobalTheory.ThKExSimple.exsimple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T05:08:31.913935+00:00
-- url     : https://prove2.me/submissions/1f1dc163-5856-438c-945c-c1c2ea023baf

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_c8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeSocleOverOfSimple
import Definitions.hex_6a.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleArchimedeanComponents
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_16.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactSubgroupUnitaryPointsSupportedAtPlaStatement
import Definitions.hex_7a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormInvariantQuotientDefiniteStatement
import Definitions.hex_0b.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactOrbitSmoothVectorFiniteStatement
import Definitions.hex_d0.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialDataLocalSmoothVectorStatement
import Definitions.hex_cf.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleExistsInvariantPairingStatement
import Definitions.hex_97.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleLocalStabiliserInvarianceStatement
import Definitions.hex_d3.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxThetaVanishingLocal
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_6b.hex_2e.Thm_Formalism_FourierDecayAlt_P_S6x6_conj_conj
import Theorems.hex_b0.hex_2e.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_subset
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_d4.hex_ce.Thm_Formalism_L2_Pj_conj_conj
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_bb.hex_ed.Thm_Formalism_MainNotions_Gaps_LevGap_conj_conj
import Theorems.hex_c4.hex_9d.Thm_Formalism_MainNotions_UnusedSlot33_HK_conj_conj
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_a8.hex_92.Thm_GlobalTheory_DoublingEv_IsTame_comp
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_0e.hex_75.Thm_GlobalTheory_FinWeil_GamAlg_conj_conj
import Theorems.hex_8e.hex_b8.Thm_GlobalTheory_FixedPrimeNorm_conj_conj
import Theorems.hex_1c.hex_6b.Thm_GlobalTheory_Formalism_L2_Col_HostOk_conj_conj
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
import Theorems.hex_e6.hex_42.Thm_GlobalTheory_GaugeEx_HermMod_conj_conj
import Theorems.hex_8a.hex_97.Thm_GlobalTheory_HomDual_conj_conj
import Theorems.hex_90.hex_8b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnitaryHeckeCharacterIdele_conj_conj
import Theorems.hex_08.hex_38.Thm_GlobalTheory_InertSign_conj_conj
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_68.hex_3d.Thm_GlobalTheory_LFun_InertChart_conj_conj
import Theorems.hex_44.hex_78.Thm_GlobalTheory_LeviFactor_FinFixed_comp
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_1d.hex_bd.Thm_GlobalTheory_LocSympl_conj_conj
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_dc.hex_2c.Thm_GlobalTheory_Mem_Chr_AntiExist_conj_conj
import Theorems.hex_57.hex_9c.Thm_GlobalTheory_Mem_DetClass_conj_conj
import Theorems.hex_13.hex_f1.Thm_GlobalTheory_Mem_EtaExt_conj_conj
import Theorems.hex_e3.hex_f5.Thm_GlobalTheory_Mem_InfGroup_conj_conj
import Theorems.hex_c2.hex_eb.Thm_GlobalTheory_NormSum_VacMove_conj_conj
import Theorems.hex_2d.hex_71.Thm_GlobalTheory_OppLagr_conj_conj
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_ab.hex_b5.Thm_GlobalTheory_QNorm_IsQuad_conj_conj
import Theorems.hex_a7.hex_3a.Thm_GlobalTheory_RatRow_conj_conj
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_e1.hex_c0.Thm_GlobalTheory_SplitIdele_conj_conj
import Theorems.hex_fc.hex_a0.Thm_GlobalTheory_SplitPlaceIdem_conj_conj
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_8e.hex_55.Thm_GlobalTheory_T_compact_orbit_smooth_vector_finite
import Theorems.hex_d1.hex_8b.Thm_GlobalTheory_T_exists_compactSubgroup_unitaryPoints_supportedAtPlace
import Theorems.hex_02.hex_f2.Thm_GlobalTheory_T_hermitian_form_invariant_quotient_definite
import Theorems.hex_4d.hex_b1.Thm_GlobalTheory_T_polynomial_data_local_smooth_vector
import Theorems.hex_92.hex_d0.Thm_GlobalTheory_T_theta_action_exists
import Theorems.hex_28.hex_73.Thm_GlobalTheory_T_triple_exists_invariant_pairing
import Theorems.hex_55.hex_68.Thm_GlobalTheory_T_triple_local_stabiliser_invariance
import Theorems.hex_9a.hex_78.Thm_GlobalTheory_ThKPolFin_polData_stable
import Theorems.hex_99.hex_9c.Thm_GlobalTheory_ThKPolStab_stab
import Theorems.hex_24.hex_20.Thm_GlobalTheory_ThK_Adapt_conj_conj
import Theorems.hex_78.hex_ea.Thm_GlobalTheory_ThK_Inhab_conj_conj
import Theorems.hex_56.hex_ee.Thm_GlobalTheory_ThK_Inhab_pairV
import Theorems.hex_e4.hex_5f.Thm_GlobalTheory_ThetaDom_pairV
import Theorems.hex_84.hex_10.Thm_GlobalTheory_TraceDualFamily_conj_conj
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_f3.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_TraceIntegralBasis_conj_conj
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct Topology
noncomputable section
open GlobalTheory GlobalTheory.ThKExSimple
namespace GlobalTheory.ThKExSimple
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Base F E) (a a' : ℕ) (G : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Geo σ a a') (X : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Chars F E) (om : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep σ G.V G.W) (om' : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep σ G.V' G.W), GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.IsTriple B G X om om' → ∀ N, GlobalTheory.ThetaFac.IsMaxTh B om (GlobalTheory.ThK.PolData B G.M) N → (∀ Ψ ∈ GlobalTheory.ThK.PolData B G.M, G.M.I om Ψ = 0 → Ψ ∈ N) → ∀ v : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Pl F, ∃ S : Submodule ℂ (GlobalTheory.ThK.Fn F a (a + a')), S ≤ GlobalTheory.ThK.PolData B G.M ∧ GlobalTheory.ThKLocSS.IsSimpleOver (GlobalTheory.ThKLocSS.opsAt om v) N S := by
  intro hK F E _ _ _ _ _ σ B a a' G X om om' hT N hmax hker v
  set D := PolData B G.M with hDdef
  set ρ := locRep (G := G) om v with hρ
  have hρapp : ∀ g : UAtSub σ G.W (evFin F v), ρ g = om (1, g.1) := fun g => rfl
  have hinv2 : ∀ x, σ (σ x) = x := GlobalTheory.ThK.Inhab.conj_conj hT.base.cm
  let 𝒦 : Set (Subgroup (UAtSub σ G.W (evFin F v))) := {K | ∃ K' : Subgroup (UA σ G.W.J),
    K = K'.comap (UAtSub σ G.W (evFin F v)).subtype ∧ (∀ g ∈ K', g ∈ UAt σ G.W (evFin F v)) ∧
    IsCompact (K' : Set (UA σ G.W.J)) ∧ (∃ O : Set (UA σ G.W.J), IsOpen O ∧ (1 : UA σ G.W.J) ∈ O ∧
      ∀ g ∈ O, g ∈ UAt σ G.W (evFin F v) → g ∈ K')}
  obtain ⟨Bf, hadd, hsmul, hherm, hpos, hinvB, hrad⟩ := GlobalTheory.T.triple_exists_invariant_pairing hK F E σ B a a' G X om om' hT
  have hD : ∀ g : UAtSub σ G.W (evFin F v), ∀ x ∈ D, ρ g x ∈ D := fun g x hx =>
    GlobalTheory.ThKPolFin.polData_stable (GlobalTheory.T.theta_action_exists hK.base) B G.M (GlobalTheory.ThK.Inhab.pairV hT) v g.1 g.2 x hx
  have hsm := GlobalTheory.T.polynomial_data_local_smooth_vector hK F E σ B a a' G X om om' hT v
  obtain ⟨S, hSD, hS⟩ := GlobalTheory.T.hermitian_form_invariant_quotient_definite ρ 𝒦 Bf D N hD hmax.le hmax.ne
    (fun g x hx => hmax.stab.fin v g.1 g.2 x hx) hadd hsmul hherm hpos
    (fun g x hx y hy => hinvB v g.1 g.2 x hx y hy)
    (fun x hx h0 => hker x hx ((hrad x hx).1 h0))
    (by
      intro x hx
      obtain ⟨U, hU, hUx⟩ := hsm x hx
      obtain ⟨K', hK'1, hK'2, hK'3, hK'4⟩ := GlobalTheory.T.exists_compactSubgroup_unitaryPoints_supportedAtPlace hinv2 G.W v U hU
      refine ⟨K'.comap (UAtSub σ G.W (evFin F v)).subtype, ⟨K', rfl, hK'1, hK'2, hK'3⟩, fun k hk => ?_⟩
      exact hUx k.1 (hK'4 hk) k.2)
    (by
      rintro K ⟨K', rfl, hK'1, hK'2, -⟩ x hx
      obtain ⟨U, hU, hUx⟩ := hsm x hx
      have := GlobalTheory.T.compact_orbit_smooth_vector_finite (om.comp (MonoidHom.inr _ _)) K' hK'2 x ⟨U, hU, fun h hh hk => hUx h hh (hK'1 h hk)⟩
      refine this.subset ?_
      rintro y ⟨k, hk, rfl⟩
      exact ⟨k.1, hk, rfl⟩)
    (by
      rintro K ⟨K', rfl, hK'1, hK'2, hK'3⟩ x hx
      obtain ⟨s, hsD, hs⟩ := GlobalTheory.T.triple_local_stabiliser_invariance hK F E σ B a a' G X om om' hT v K' hK'1 hK'2 hK'3 x hx
      refine ⟨s, hsD, fun y hy hfix => ?_⟩
      obtain ⟨z, hz, hIz⟩ := hs y hy (fun k hk => hfix ⟨k, hK'1 k hk⟩ hk)
      have hyD : y ∈ D := by
        refine Submodule.span_le.2 ?_ hy
        rintro _ ⟨g, rfl⟩
        exact hD g x hx
      have hzD : z ∈ D := Submodule.span_le.2 hsD hz
      exact ⟨z, hz, (hrad _ (D.sub_mem hyD hzD)).2 hIz⟩)
  refine ⟨S, hSD, ?_⟩
  have hT' : Set.range ρ = GlobalTheory.ThKLocSS.opsAt om v := by
    ext T
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨g.1, g.2, rfl⟩
    · rintro ⟨h, hh, rfl⟩
      exact ⟨⟨h, hh⟩, rfl⟩
  rwa [← hT']
end GlobalTheory.ThKExSimple
