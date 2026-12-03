-- Prove2me | Definitions.hex_c1.hex_36.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagM3PadicGlobal
-- name    : Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagM3PadicGlobal
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T03:47:30.78309+00:00
-- url     : https://prove2.me/theorems/c136ee99-6232-585f-9517-436879cfea79
-- title:
--   Flag M3 Padic Global
-- statement:
--   Definitions and structural lemmas for Flag M3 Padic Global, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/FlagM3PadicGlobal.lean

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_74.hex_02.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CycNumIntAndComb
import Definitions.hex_cc.hex_90.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FinitePlacesModelFamilyStatement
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
namespace GlobalTheory.CompanionTheory.Ar.Num.PlacesFlagM3
section Numbers
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
end Numbers
section Transfer
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
end Transfer
section Ring
variable {A : Type} [CommRing A] [IsDedekindDomain A] [Module.Finite ℤ A]
end Ring
section Main
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] {y : (Σ k, ι k) → Ω}
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
end Main
end GlobalTheory.CompanionTheory.Ar.Num.PlacesFlagM3


