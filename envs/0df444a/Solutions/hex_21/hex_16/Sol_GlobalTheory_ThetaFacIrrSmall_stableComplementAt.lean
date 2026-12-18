-- Prove2me | solution 1 for GlobalTheory.ThetaFacIrrSmall.stableComplementAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T05:39:38.077823+00:00
-- url     : https://prove2.me/submissions/488eeb22-cde3-4d90-9f13-bd334f62799b

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_8a.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureLApply
import Definitions.hex_c8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeSocleOverOfSimple
import Definitions.hex_8d.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaxNotMem
import Definitions.hex_91.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearUpdate
import Definitions.hex_00.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOfMemSpanImage
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_0d.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMultilinearFactorization
import Definitions.hex_0f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultilinearQuotientFactorization
import Definitions.hex_8f.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumMultilinearVacuumOutside
import Definitions.hex_03.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableComplementInSocle
import Definitions.hex_52.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxThetaVanishingArchimedean
import Definitions.hex_00.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelCoinvariantStatement
import Definitions.hex_82.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationCmExtensionStatement
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_79.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaExistsDataStatement
import Definitions.hex_ad.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaPolynomialLinesInvarianceStatement
import Definitions.hex_fc.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedThetaLiftCuspIntegralStatement
import Definitions.hex_75.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleLowPartIdentityStatement
import Definitions.hex_8c.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedDataLocalIdentityRealStatement
import Definitions.hex_7a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedDataLocalIdentityFiniteStatement
import Definitions.hex_a1.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerMemSpanStatement
import Definitions.hex_31.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleAdaptedEigen
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_76.hex_a2.Thm_Formalism_FourierDecayAlt_P_Qx8_Sm_comm
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_16.hex_14.Thm_GlobalTheory_FinWeilO_IsLatRep_comm
import Theorems.hex_26.hex_08.Thm_GlobalTheory_FinWeil_IsHeis_comm
import Theorems.hex_33.hex_86.Thm_GlobalTheory_FockAlg_HarmStable_DegZero_comm
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_79.hex_ee.Thm_GlobalTheory_Published_SvN_Ops_comm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_47.hex_a9.Thm_GlobalTheory_RowPar_LocWIndep_at
import Theorems.hex_08.hex_e4.Thm_GlobalTheory_SmGL_IsProductIso_comm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_c3.hex_ac.Thm_GlobalTheory_T_matched_data_local_identity_finite
import Theorems.hex_45.hex_c6.Thm_GlobalTheory_T_matched_data_local_identity_real
import Theorems.hex_69.hex_e4.Thm_GlobalTheory_T_matched_pair_theta_exists_data
import Theorems.hex_21.hex_2b.Thm_GlobalTheory_T_matched_triple_lowPart_identity
import Theorems.hex_55.hex_a8.Thm_GlobalTheory_ThKLocSS_commute_of_evI_evFin
import Theorems.hex_65.hex_dd.Thm_GlobalTheory_ThKLocSS_exists_opStable_compl_of_socleOver_eq
import Theorems.hex_8d.hex_c4.Thm_GlobalTheory_ThKLocSS_isSimpleOver_map
import Theorems.hex_d0.hex_27.Thm_GlobalTheory_ThKLocSS_le_socleOver
import Theorems.hex_07.hex_b6.Thm_GlobalTheory_ThKLocSS_le_socleOver_of_simple
import Theorems.hex_51.hex_3b.Thm_GlobalTheory_ThKLocSS_opStable_opsAt_iff
import Theorems.hex_20.hex_f4.Thm_GlobalTheory_ThKLocSS_socleOver_le
import Theorems.hex_4d.hex_2a.Thm_GlobalTheory_ThKSocFin_isSimpleOver_map
import Theorems.hex_de.hex_15.Thm_GlobalTheory_ThetaFacCompl_inv_mem_KInf
import Theorems.hex_5a.hex_e7.Thm_PI_StabSplit_Alg_comm
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.ThetaFacIrrSmall
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThetaFacIrrSmall
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Base F E) (a a' : ℕ) (G : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Geo σ a a') (X : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Chars F E) (om : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep σ G.V G.W) (om' : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep σ G.V' G.W) (R : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.RealMaps F a a') (Rf : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.FinMaps F a a'), GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.IsMatched B G X om om' R Rf → ∀ N, GlobalTheory.ThetaFac.IsMaxTh B om' (GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁) N → (∀ Ψ ∈ (GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁), G.M'.I om' Ψ = 0 → Ψ ∈ N) → ∀ (v : Pl F) (P : Submodule ℂ (Fn F a' (a + a'))), N ≤ P → P ≤ (GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁) → (∀ h ∈ UAt σ G.W (evFin F v), ∀ Φ ∈ P, om' (1, h) Φ ∈ P) → ∃ C : Submodule ℂ (Fn F a' (a + a')), C ≤ (GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁) ∧ (∀ h ∈ UAt σ G.W (evFin F v), ∀ Φ ∈ C, om' (1, h) Φ ∈ C) ∧ P ⊔ C = (GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁) ∧ P ⊓ C = N := by
  intro hKP F E _ _ _ _ _ σ B a a' G X om om' R Rf hM N hN hker v P hNP hPD hP
  have hcpt : ∀ k ∈ KInf σ G.W B.emb, ∀ Φ ∈ GlobalTheory.ThKLocSS.socleOver (GlobalTheory.ThKLocSS.opsAt om' v) N (GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁),
      om' (1, k) Φ ∈ GlobalTheory.ThKLocSS.socleOver (GlobalTheory.ThKLocSS.opsAt om' v) N (GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁) := by
    intro k hk Φ hΦ
    have hk' := GlobalTheory.ThetaFacCompl.inv_mem_KInf B.emb hk
    have hfD := (GlobalTheory.T.matched_pair_theta_exists_data hKP F E σ B a a' G X om om' R Rf hM).2 k hk
    have hfg : om' (1, k) * om' (1, k⁻¹) = 1 := by
      rw [← map_mul, Prod.mk_mul_mk, mul_one, mul_inv_cancel, ← Prod.one_eq_mk, map_one]
    have hgf : om' (1, k⁻¹) * om' (1, k) = 1 := by
      rw [← map_mul, Prod.mk_mul_mk, mul_one, inv_mul_cancel, ← Prod.one_eq_mk, map_one]
    have comm : ∀ k₀ ∈ KInf σ G.W B.emb, ∀ t ∈ GlobalTheory.ThKLocSS.opsAt om' v, t * om' (1, k₀) = om' (1, k₀) * t := by
      rintro k₀ hk₀ _ ⟨h₀, hh₀, rfl⟩
      rw [← map_mul, ← map_mul, Prod.mk_mul_mk, Prod.mk_mul_mk, mul_one,
        GlobalTheory.ThKLocSS.commute_of_evI_evFin v hk₀.1 hh₀]
    have hfN : N.map (om' (1, k)) ≤ N := Submodule.map_le_iff_le_comap.2 fun x hx => hN.stab.cpt k hk x hx
    have hgN : N.map (om' (1, k⁻¹)) ≤ N := Submodule.map_le_iff_le_comap.2 fun x hx => hN.stab.cpt k⁻¹ hk' x hx
    have hle : GlobalTheory.ThKLocSS.socleOver (GlobalTheory.ThKLocSS.opsAt om' v) N (GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁) ≤
        (GlobalTheory.ThKLocSS.socleOver (GlobalTheory.ThKLocSS.opsAt om' v) N (GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁)).comap (om' (1, k)) := by
      refine sup_le (fun x hx => GlobalTheory.ThKLocSS.le_socleOver _ N _ (hfN ⟨x, hx, rfl⟩)) (sSup_le ?_)
      rintro S ⟨hSD, hS⟩
      refine Submodule.map_le_iff_le_comap.1 (GlobalTheory.ThKLocSS.le_socleOver_of_simple _ ?_ ?_)
      · rintro _ ⟨x, hx, rfl⟩; exact hfD x (hSD hx)
      · exact GlobalTheory.ThKLocSS.isSimpleOver_map _ _ hfg hgf hfN hgN (comm k hk) (comm k⁻¹ hk') hS
    exact hle hΦ
  have hWS : GlobalTheory.ThetaFac.WStable B om' (GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁) (GlobalTheory.ThKLocSS.socleOver (GlobalTheory.ThKLocSS.opsAt om' v) N (GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁)) :=
    ⟨GlobalTheory.T.matched_data_local_identity_real hKP F E σ B a a' G X om om' R Rf hM N hN v, GlobalTheory.T.matched_data_local_identity_finite hKP F E σ B a a' G X om om' R Rf hM N hN v, hcpt⟩
  obtain ⟨S, hSD, hS⟩ := GlobalTheory.T.matched_triple_lowPart_identity hKP F E σ B a a' G X om om' R Rf hM N hN hker v
  set D := (GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁) with hD
  set T := GlobalTheory.ThKLocSS.opsAt om' v with hTdef
  have hND : N ≤ D := hN.le
  have hsoc : GlobalTheory.ThKLocSS.socleOver T N D = D := by
    rcases hN.max _ (GlobalTheory.ThKLocSS.le_socleOver T N D) (GlobalTheory.ThKLocSS.socleOver_le T hND) hWS with h | h
    · exfalso
      have := GlobalTheory.ThKLocSS.le_socleOver_of_simple T hSD hS
      rw [h] at this
      exact lt_irrefl _ (lt_of_lt_of_le hS.1 this)
    · exact h
  have hNs : GlobalTheory.ThKLocSS.OpStable T N := (GlobalTheory.ThKLocSS.opStable_opsAt_iff om' v N).2 (hN.stab.fin v)
  have hPs : GlobalTheory.ThKLocSS.OpStable T P := (GlobalTheory.ThKLocSS.opStable_opsAt_iff om' v P).2 hP
  obtain ⟨C, hCD, hCs, hsup, hinf⟩ :=
    GlobalTheory.ThKLocSS.exists_opStable_compl_of_socleOver_eq _ T N D P hND hNs hsoc hNP hPD hPs
  exact ⟨C, hCD, (GlobalTheory.ThKLocSS.opStable_opsAt_iff om' v C).1 hCs, hsup, hinf⟩
end GlobalTheory.ThetaFacIrrSmall
