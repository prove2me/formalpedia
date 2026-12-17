-- Prove2me | solution 1 for GlobalTheory.ThetaFibMaxSo.fibMax
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:25:11.776347+00:00
-- url     : https://prove2.me/submissions/fa123b72-5a29-4466-acc4-be3aca710bcf

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_8a.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureLApply
import Definitions.hex_c8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeSocleOverOfSimple
import Definitions.hex_91.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearUpdate
import Definitions.hex_86.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivOpSpec
import Definitions.hex_dc.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaNonvanishing
import Definitions.hex_77.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureMemPureSpanG
import Definitions.hex_5c.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleLocalActionAtSpecialPlaceStatement
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_ad.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaPolynomialLinesInvarianceStatement
import Definitions.hex_4e.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedThetaLiftCuspIntegral
import Theorems.hex_73.hex_99.Thm_GlobalTheory_ThetaFibMaxSo_fin_so
import Theorems.hex_bf.hex_6c.Thm_GlobalTheory_ThetaFibMaxSo_polSo_eq_DG
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_e2.hex_a3.Thm_GlobalTheory_InertChar_core
import Theorems.hex_13.hex_98.Thm_GlobalTheory_InertDoubleCoset_core
import Theorems.hex_4e.hex_f1.Thm_GlobalTheory_InertSign_core
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_75.hex_84.Thm_GlobalTheory_QuadSymbol_NormIndex_core
import Theorems.hex_67.hex_1c.Thm_GlobalTheory_SectionRingIso_core
import Theorems.hex_d3.hex_06.Thm_GlobalTheory_T_theta_polynomial_lines_invariance
import Theorems.hex_47.hex_23.Thm_GlobalTheory_ThetaFibMaxG_core
import Theorems.hex_28.hex_01.Thm_GlobalTheory_ThetaFibMax_core
import Theorems.hex_e5.hex_54.Thm_GlobalTheory_ThetaFibMax_howe_pair
import Theorems.hex_04.hex_61.Thm_P2M_GlobalTheory_ThK_Inhab_pairV__320446c4615b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaFibMaxSo
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.ThetaFibMax GlobalTheory.ThetaFibMaxG
open scoped TensorProduct
namespace GlobalTheory.ThetaFibMaxSo
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Base F E) (a a' : ℕ) (G : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Geo σ a a') (X : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Chars F E) (om : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep σ G.V G.W) (om' : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep σ G.V' G.W) (R : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.RealMaps F a a') (Rf : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.FinMaps F a a'), GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.IsMatched B G X om om' R Rf → ∀ N, GlobalTheory.ThetaFac.IsMaxTh B om' (GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁) N → ∀ (φ : ∀ v : Pl F, (Fin a' × Fin (a + a') → Fv F v) → ℂ), (∀ v, φ v ∈ SB _) → (∀ᶠ v in Filter.cofinite, φ v = G.M'.vac v) → φ B.v₁ ∈ Submodule.span ℂ (G.M'.SoLoc B.ψ B.τ₁) → ∀ P : Submodule ℂ (SInf F (Fin a' × Fin (a + a'))), GlobalTheory.Published.ThetaSubInf G.M' B.ψ B.emb om' P → G.M'.Pol B.ψ B.emb ⊓ N.comap (GlobalTheory.ThetaFacInf.pureL φ) ≤ P → P ≠ G.M'.Pol B.ψ B.emb → P ≤ N.comap (GlobalTheory.ThetaFacInf.pureL φ) := by
  intro hKP F E _ _ _ _ _ σ B a a' G X om om' R Rf hM N hN φ hSB hev hv1 P hP _ hne
  have hT := hM.triple
  have hstd := hT.geo.hM'.std
  obtain ⟨hP1, hP2, hP3, hP4⟩ := GlobalTheory.T.theta_polynomial_lines_invariance hKP F E σ B a a' G X om om' hT
  obtain ⟨hchain, hsum⟩ := howe_pair hKP (GlobalTheory.ThK.Inhab.pairV' hT)
  rw [polSo_eq_DG B G.M' hstd] at hN
  exact core hstd (fun φ h => ⟨h.1, h.2.1⟩) hP1 hP2 hP3 hP4 (fun P' v h hh => fin_so hKP hT P' v h hh) hchain hsum hN
    (φ := φ) ⟨hSB, hev, hv1⟩ P hP hne
end GlobalTheory.ThetaFibMaxSo
