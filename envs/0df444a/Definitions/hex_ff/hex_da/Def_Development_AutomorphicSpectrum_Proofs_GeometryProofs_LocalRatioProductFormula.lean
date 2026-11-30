-- Prove2me | Definitions.hex_ff.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRatioProductFormula
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRatioProductFormula
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T09:08:46.63298+00:00
-- url     : https://prove2.me/theorems/ffdaf7c1-362b-5cd3-92ad-e4a99d56177f
-- title:
--   Local Ratio Product Formula
-- statement:
--   Definitions and structural lemmas for Local Ratio Product Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LocalRatioProductFormula.lean

import Mathlib
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.RootHt GroundTheory.Heights₂.Heights
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.RootHt.RatioSum
variable {L : Type} [Field L] [NumberField L]
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
def badPlaces (w : (Σ k, J k) → L) : Set (FinitePlace L) :=
  ⋃ p : Σ k, J k, {v | w p ≠ 0 ∧ v (w p) ≠ 1}
end GlobalTheory.CompanionTheory.Ar.RootHt.RatioSum


