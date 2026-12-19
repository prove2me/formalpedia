-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.CkPullBirat.pull_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T04:10:28.972718+00:00
-- url     : https://prove2.me/submissions/d166f107-507e-4683-adab-014ab9d0619f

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
import Definitions.hex_00.hex_15.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SameGenericBaseExtension
import Theorems.hex_d7.hex_c8.Thm_GlobalTheory_CompanionTheory_Ar_CkPullBirat_closure_closure
import Theorems.hex_a0.hex_ed.Thm_PositivityTheory_Xgn_A_pull_preserve_below_ne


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.CkPullBirat
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (restrictChart)
namespace GlobalTheory.CompanionTheory.Ar.CkPullBirat
theorem _root_.solution {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {Ω : Type}
    [Field Ω] [Algebra O Ω] {K K' K₁ : Type} [Fintype K] [Fintype K'] [Fintype K₁]
    {ι : K → Type} {ι' : K' → Type} {ι₁ : K₁ → Type} [∀ k, Fintype (ι k)] [∀ k, Fintype (ι' k)]
    [∀ k, Fintype (ι₁ k)] (x : (Σ k, ι k) → Ω) (z : (Σ k, ι' k) → Ω) (z₁ : (Σ k, ι₁ k) → Ω)
    {N : ℕ} {V : Type} [AddCommGroup V] [Module Ω V] (E : ChartBundle O (mseg x) N V)
    (EB : ChartBundle O (mseg (joinCoord x z)) N V)
    (E₁ : ChartBundle O (mseg (joinCoord (joinCoord x z) z₁)) N V)
    (E₂ : ChartBundle O (mseg (joinCoord x (joinCoord z z₁))) N V)
    (hp : IsPull O x z E EB) (hp₁ : IsPull O (joinCoord x z) z₁ EB E₁)
    (hc : ∀ s, mseg (joinCoord x (joinCoord z z₁)) s =
        mseg (joinCoord (joinCoord x z) z₁) (assocChart s) ∧
      chartRing O (mseg (joinCoord x (joinCoord z z₁))) s =
        chartRing O (mseg (joinCoord (joinCoord x z) z₁)) (assocChart s))
    (hl : ∀ s, E₂.lat s = E₁.lat (assocChart s)) :
    IsPull O x (joinCoord z z₁) E E₂ := by
  intro s hs
  have hs₁ : mseg (joinCoord (joinCoord x z) z₁) (assocChart s) ≠ 0 := (hc s).1 ▸ hs
  have hs₀ := PositivityTheory.Xgn.A_pull_preserve.below_ne _ _ _ hs₁
  rw [hl s, hp₁ _ hs₁, hp _ hs₀, (hc s).2,
    closure_closure _ _ (JoinPullbackAlt.chartRing_le_join O _ _ _ hs₁)]
  rfl
end GlobalTheory.CompanionTheory.Ar.CkPullBirat
