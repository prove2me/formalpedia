-- Prove2me | Definitions.hex_4a.hex_9d.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeLatticeFlagBoundAllPlaces
-- name    : Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeLatticeFlagBoundAllPlaces
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T09:04:06.454978+00:00
-- url     : https://prove2.me/theorems/4a9d45a8-eb15-550c-9a30-4c1942c0d1f9
-- title:
--   Hodge Lattice Flag Bound All Places
-- statement:
--   Definitions and structural lemmas for Hodge Lattice Flag Bound All Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Statements/GeometryStatements/HodgeLatticeFlagBoundAllPlaces.lean

import Mathlib
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.CompanionTheory.Ar
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar.Num
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal)
def HodgeLatticeFlagBoundAllPlaces : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l)
    (c : Coeff l) (O₀ : Type) [CommRing O₀] (β : O₀ →+* c.F) (Y : Model Xo c β) (S : Finset ℕ) (Ω : Type) [Field Ω]
    (K : Type) [Fintype K] [DecidableEq K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω)
    (𝔐 : HodgeCpt Y S y) (d : ℕ), IsArithVar (mCoordIdeal y) (d + 1) →
    ∀ p ∈ S, HT.HTFree 𝔐 p → ∀ (g : ℕ), Module.finrank Ω 𝔐.Li = g → ∀ (b : Fin g → 𝔐.Li) (b' : Fin g → Module.Dual Ω 𝔐.Li)
      (lie om : LocPair J ℤ (Fin g)),
      IsLatFlagPair y (overPrime 𝔐.ξ p) 𝔐.M.lat (𝔐.wholeW (p ^ 𝔐.R p)) b lie →
      IsLatFlagPair y (overPrime 𝔐.ξ p) 𝔐.M.omLat (𝔐.M.htOm 𝔐.t.PP.L (p ^ 𝔐.R p)) b' om →
      ∀ (A : Type) [CommRing A] [Algebra A Ω] [IsIntegralClosure A ℤ Ω],
      AtPlacesOver A Ω p fun O _ _ _ _ =>
        BundleChernComparison (pointIdeal O y) d p (lie.map (Int.castRingHom O)) (om.map (Int.castRingHom O))
end GlobalTheory.CompanionTheory.Ar


