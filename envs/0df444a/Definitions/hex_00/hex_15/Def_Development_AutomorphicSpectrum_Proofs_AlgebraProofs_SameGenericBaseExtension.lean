-- Prove2me | Definitions.hex_00.hex_15.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SameGenericBaseExtension
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SameGenericBaseExtension
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T04:06:32.253138+00:00
-- url     : https://prove2.me/theorems/0015af16-86f6-5b25-a5ef-fe017016b776
-- title:
--   Same Generic Base Extension
-- statement:
--   Definitions and structural lemmas for Same Generic Base Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/SameGenericBaseExtension.lean

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_64.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_PluckerCoord
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_0c.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ClassListMapDomainPerm
import Definitions.hex_f5.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairNumberRelabel
import Definitions.hex_3f.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinJoinPull
import Definitions.hex_c3.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SameGenericFlagComparisonStatement
import Definitions.hex_09.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SameGenericBundleChain
import Definitions.hex_5e.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SameGenericFlagDifferenceStatement
import Definitions.hex_8b.hex_f2.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XPullPreserve
import Definitions.hex_f8.hex_5c.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XRelabelBundle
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
namespace GlobalTheory.CompanionTheory.Ar.CkPullBirat
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (restrictChart)
section Numbers
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {K₁ K₂ : Type} [DecidableEq K₁] [DecidableEq K₂] {ι₁ : K₁ → Type} {ι₂ : K₂ → Type}
  (e : K₁ ≃ K₂) (σ : (Σ k, ι₁ k) ≃ (Σ k, ι₂ k))
end Numbers
section Assoc
variable {K K' K₁ : Type} (ι : K → Type) (ι' : K' → Type) (ι₁ : K₁ → Type)
def assocEquiv : (Σ k : (K ⊕ K') ⊕ K₁, Sum.elim (Sum.elim ι ι') ι₁ k) ≃
    (Σ k : K ⊕ (K' ⊕ K₁), Sum.elim ι (Sum.elim ι' ι₁) k) where
  toFun
    | ⟨.inl (.inl k), i⟩ => ⟨.inl k, i⟩
    | ⟨.inl (.inr k), i⟩ => ⟨.inr (.inl k), i⟩
    | ⟨.inr k, i⟩ => ⟨.inr (.inr k), i⟩
  invFun
    | ⟨.inl k, i⟩ => ⟨.inl (.inl k), i⟩
    | ⟨.inr (.inl k), i⟩ => ⟨.inl (.inr k), i⟩
    | ⟨.inr (.inr k), i⟩ => ⟨.inr k, i⟩
  left_inv := by rintro ⟨(k | k) | k, i⟩ <;> rfl
  right_inv := by rintro ⟨k | k | k, i⟩ <;> rfl
variable {ι ι' ι₁}
def assocChart (s : ∀ k : K ⊕ (K' ⊕ K₁), Sum.elim ι (Sum.elim ι' ι₁) k) :
    ∀ k : (K ⊕ K') ⊕ K₁, Sum.elim (Sum.elim ι ι') ι₁ k
  | .inl (.inl k) => s (.inl k)
  | .inl (.inr k) => s (.inr (.inl k))
  | .inr k => s (.inr (.inr k))
end Assoc
end GlobalTheory.CompanionTheory.Ar.CkPullBirat


