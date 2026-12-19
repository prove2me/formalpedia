-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.LineCk.chartHom_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T04:21:21.015552+00:00
-- url     : https://prove2.me/submissions/c06dd81c-be2f-4eb8-8b94-a21980cafd67

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_0c.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ClassListMapDomainPerm
import Definitions.hex_2f.hex_84.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChernClassOnFlagPairStatement
import Definitions.hex_24.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LineBundleModelDegree
import Theorems.hex_37.hex_1b.Thm_GlobalTheory_CompanionTheory_Ar_Num_LineCk_map_aeval_of
import Theorems.hex_8c.hex_67.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockFnField_ratio_mem_eee1bd97f4ef
import Theorems.hex_7c.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HilbertSamuel_P1_ratio_mem_d90351846c1a
import Theorems.hex_47.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_JoinTwoModels_ratio_mem_f4c4da77c024
import Theorems.hex_54.hex_1c.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_TwistedDualGensExist_ratio_mem_bfdbef1de55d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg liftVar fnField ck rootNum SameGeneric LatLE IsPull IsPullBC IsSubQuot QuotIso IsFrobPres FlagModel modelDeg)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.LineCk
variable {O : Type*} [CommRing O] {Ω : Type*} [Field Ω] [Algebra O Ω]
  {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GlobalTheory.CompanionTheory.Ar.Num.LineCk
theorem _root_.solution (x : (Σ k, ι k) → Ω) {s : ∀ k, ι k} (hs : mseg x s ≠ 0) (h : MRing ι O) :
    ((chartHom (O := O) x hs h : chartRing O (mseg x) s) : Ω) =
      aeval (fun p : Σ k, ι k => x p / x ⟨p.1, s p.1⟩) h := by
  have := map_aeval_of (O := O) (chartRing O (mseg x) s).val.toRingHom (fun c => rfl)
    (fun p => (⟨x p / x ⟨p.1, s p.1⟩, ratio_mem x hs p⟩ : chartRing O (mseg x) s)) h
  exact this
end GlobalTheory.CompanionTheory.Ar.Num.LineCk
