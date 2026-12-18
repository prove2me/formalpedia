-- Prove2me | solution 1 for GlobalTheory.ThetaFacIrrSmall.killFin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T05:45:03.158368+00:00
-- url     : https://prove2.me/submissions/cfe651c5-270f-4a82-88e3-860fe9960415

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
import Theorems.hex_c9.hex_41.Thm_GlobalTheory_ThetaFacIrrSmall_det_ne_zero_of_triple
import Theorems.hex_69.hex_f2.Thm_GlobalTheory_ThetaFacIrrSmall_radZero
import Theorems.hex_d7.hex_4f.Thm_GlobalTheory_ThetaFacIrrSmall_ker_maximal
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_3b.hex_98.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_std
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_79.hex_62.Thm_Formalism_FourierDecayAlt_P_RecText_geo
import Theorems.hex_9e.hex_70.Thm_Formalism_FourierDecayAlt_P_SkewHermitianParts_skew
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_76.hex_a9.Thm_GlobalTheory_BigCell_skew
import Theorems.hex_1e.hex_60.Thm_GlobalTheory_BigNZ_Fam_std
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_fe.hex_a9.Thm_GlobalTheory_FinUniq_ker_maximal
import Theorems.hex_f0.hex_f4.Thm_GlobalTheory_FinWeil_IsHeis_skew
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_f4.hex_df.Thm_GlobalTheory_Mem_Lift_DCalc_skew
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_47.hex_a9.Thm_GlobalTheory_RowPar_LocWIndep_at
import Theorems.hex_65.hex_8e.Thm_GlobalTheory_SmoothConv_EntrySmoothAt_skew
import Theorems.hex_d8.hex_8c.Thm_GlobalTheory_T_weil_representation_cm_extension
import Theorems.hex_04.hex_61.Thm_P2M_GlobalTheory_ThK_Inhab_pairV__320446c4615b
import Theorems.hex_90.hex_37.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_triple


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
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Base F E) (a a' : ℕ) (G : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Geo σ a a') (X : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Chars F E) (om : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep σ G.V G.W) (om' : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep σ G.V' G.W) (R : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.RealMaps F a a') (Rf : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.FinMaps F a a'), GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.IsMatched B G X om om' R Rf → ∀ N, GlobalTheory.ThetaFac.IsMaxTh B om' (GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁) N → (∀ Ψ ∈ (GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁), G.M'.I om' Ψ = 0 → Ψ ∈ N) → ∀ (f : SInf F (Fin a' × Fin (a + a'))) (φ : ∀ v : Pl F, (Fin a' × Fin (a + a') → Fv F v) → ℂ), f ∈ G.M'.Pol B.ψ B.emb → (∀ v, φ v ∈ SB _) → (∀ᶠ v in Filter.cofinite, φ v = G.M'.vac v) → φ B.v₁ ∈ Submodule.span ℂ (G.M'.SoLoc B.ψ B.τ₁) → ∀ v, v ≠ B.v₁ → Rf.p' v (φ v) = 0 → GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f φ ∈ N := by
  intro hKP F E _ _ _ _ _ σ B a a' G X om om' R Rf hM N hN hI f φ hf hφ hφc h1 v hv1 hv
  by_contra hn
  have hT := hM.triple
  obtain ⟨P, hPm, hPv⟩ := radZero hKP F E σ B a a' G X om om' R Rf hM N hN hI f φ hf hφ hφc h1 hn v hv1
  obtain ⟨hdV, hdW⟩ := det_ne_zero_of_triple hT
  have hp := GlobalTheory.ThK.Inhab.pairV' hT
  have e := GlobalTheory.T.weil_representation_cm_extension hKP.base hKP.howeDualityUnitary hKP.minguezThetaGL F E σ hT.base.cm a' (a + a') G.V' G.W G.M' B.ψ
    X.α (X.α / X.β) om' hT.base.std hT.geo.hV'.herm hdV hT.geo.hW.skew hdW hp.resX hp.resW hp.hX hp.hW hT.weil' v P _ hPm
    (ker_maximal hKP hT hM.fin v)
  rw [e] at hPv
  exact hPv (Submodule.mem_inf.2 ⟨LinearMap.mem_ker.2 hv, hφ v⟩)
end GlobalTheory.ThetaFacIrrSmall
