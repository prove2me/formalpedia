-- Prove2me | Definitions.hex_a0.hex_0b.Def_Development_WeilBound_CoreStatements_IdealCycleValues_IntNumLComapBaseExtension
-- name    : Development_WeilBound_CoreStatements_IdealCycleValues_IntNumLComapBaseExtension
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T08:55:28.60613+00:00
-- url     : https://prove2.me/theorems/a00b9e73-2ab0-542a-ae94-b314462f289c
-- title:
--   Int Num LComap Base Extension
-- statement:
--   Definitions and structural lemmas for Int Num LComap Base Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/IntNumLComapBaseExtension.lean

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_4f.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PEventualValueFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top GroundTheory.Heights₂.Heights.ModelLeaves
open ReciprocityTheory.ChartRestriction.G.Geo (HermLine IsSmoothHerm IsArithVar IsHorizontal mcPts mCoordIdeal IsIntersectionFamily IsIntersectionSystem IntersectionSystem ptsIntegral geoNum charOf recR arInt ChartBundle chartRing)
namespace BaseChangeColon.PlField
section Eventual
variable {K : Type}
end Eventual
section Charts
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}
noncomputable def ex (c : ∀ k, ι k) (n : ℕ) : (Σ k, ι k) →₀ ℕ := ∑ k, Finsupp.single ⟨k, c k⟩ n
variable [∀ k, Fintype (ι k)]
end Charts
section Fields
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}
  {F F' : Type} [Field F] [Field F'] [Algebra F F'] (V' : Ideal (MRing ι F'))
def Good (n : ℕ) (c : ∀ k, ι k) (a : F') : Prop :=
  ∃ G : MRing ι F, IsMultiHomog G (fun _ => n) ∧
    C a * (∏ k, X ⟨k, c k⟩) ^ n - MvPolynomial.map (algebraMap F F') G ∈ V'
variable {V'}
end Fields
end BaseChangeColon.PlField


