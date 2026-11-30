-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.PullPreserve.pull_preserve
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:13:26.537002+00:00
-- url     : https://prove2.me/submissions/2c9a5bf5-ffac-4046-b629-2978964a91df

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_c5.hex_23.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsExtraRest
import Definitions.hex_9b.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChartBundleBaseExtensionUnique
import Theorems.hex_49.hex_80.Thm_GlobalTheory_CompanionTheory_Ar_Num_PullPreserve_exists_const_smul_mem
import Theorems.hex_37.hex_5a.Thm_GlobalTheory_CompanionTheory_Ar_Num_PullPreserve_mem_span_scaled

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.PullPreserve
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (restrictChart)
namespace GlobalTheory.CompanionTheory.Ar.Num.PullPreserve
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (Ω : Type) [Field Ω] [Algebra O Ω] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (x : (Σ k, ι k) → Ω) (N : ℕ) (V : Type) [AddCommGroup V] [Module Ω V] (E E' : ChartBundle O (mseg x) N V) (K' : Type) [Fintype K'] [DecidableEq K'] (ι' : K' → Type) [∀ k, Fintype (ι' k)] (z : (Σ k, ι' k) → Ω) (EB E'B : ChartBundle O (mseg (joinCoord x z)) N V), IsPull O x z E EB → IsPull O x z E' E'B → (LatLE O x E E' → LatLE O (joinCoord x z) EB E'B) ∧ (SameGeneric O x E E' → SameGeneric O (joinCoord x z) EB E'B) ∧ (∀ c : Ω, IsScaled x c E.lat E'.lat → IsScaled (joinCoord x z) c EB.lat E'B.lat) := by
  intro O _ _ _ Ω _ _ K _ _ ι _ x N V _ _ E E' K' _ _ ι' _ z EB E'B hE hE'
  have hx : ∀ s, mseg (joinCoord x z) s ≠ 0 → mseg x (restrictChart s) ≠ 0 := by
    intro s hs h
    apply hs
    have e : mseg (joinCoord x z) s =
        mseg x (restrictChart s) * mseg z (fun k => s (.inr k)) := by
      simp only [mseg, Fintype.prod_sum_type]
      rfl
    rw [e, h, zero_mul]
  refine ⟨fun h s hs => ?_, fun h s hs => ⟨fun v hv => ?_, fun v hv => ?_⟩,
    fun c h s hs v => ?_⟩
  · rw [hE s hs, hE' s hs]
    refine AddSubgroup.closure_mono ?_
    rintro _ ⟨a, ha, e, he, rfl⟩
    exact ⟨a, ha, e, h _ (hx s hs) he, rfl⟩
  · rw [hE s hs] at hv
    rw [hE' s hs]
    exact exists_const_smul_mem _ _ _ (h _ (hx s hs)).1 hv
  · rw [hE' s hs] at hv
    rw [hE s hs]
    exact exists_const_smul_mem _ _ _ (h _ (hx s hs)).2 hv
  · rw [hE s hs, hE' s hs]
    exact mem_span_scaled _ _ _ c (h _ (hx s hs)) v
end GlobalTheory.CompanionTheory.Ar.Num.PullPreserve
