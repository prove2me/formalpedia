-- Prove2me | Definitions.hex_de.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordRelationsHomogeneous
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordRelationsHomogeneous
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T23:45:03.848994+00:00
-- url     : https://prove2.me/theorems/deb18661-e0cd-5561-9743-cdb7d57a98d7
-- title:
--   Coord Relations Homogeneous
-- statement:
--   Definitions and structural lemmas for Coord Relations Homogeneous, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CoordRelationsHomogeneous.lean

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_fb.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SmallPointsCoordRatioBoundStatement
import Definitions.hex_74.hex_2a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MatchStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.FormFamilies
open MvPolynomial
section Val
variable {Ω : Type} [Field Ω]
end Val
section Pts
variable {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
  (y : (Σ k, J k) → Ω)
end Pts
section Homog
variable {σ : Type*}
def homogAt (i : σ) (G : MvPolynomial σ ℤ) : MvPolynomial σ ℤ :=
  ∑ m ∈ Finset.range (G.totalDegree + 1), X i ^ (G.totalDegree - m) * homogeneousComponent m G
end Homog
section Main
variable {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
  (y : (Σ k, J k) → Ω)
def ratio (k₀ : K) (i : J k₀) : J k₀ → Ω := fun j => y ⟨k₀, j⟩ / y ⟨k₀, i⟩
def chartSub [CharZero Ω] (k₀ : K) (i : J k₀) : Subring Ω :=
  (Algebra.adjoin ℚ (Set.range (ratio y k₀ i))).toSubring
def ratioA [CharZero Ω] (k₀ : K) (i : J k₀) : J k₀ → chartSub y k₀ i :=
  fun j => ⟨ratio y k₀ i j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
end Main
end GlobalTheory.CompanionTheory.Ar.FormFamilies


