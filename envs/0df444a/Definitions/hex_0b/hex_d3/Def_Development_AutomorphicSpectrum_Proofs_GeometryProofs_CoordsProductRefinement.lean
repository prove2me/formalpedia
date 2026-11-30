-- Prove2me | Definitions.hex_0b.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsProductRefinement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsProductRefinement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T09:01:46.645051+00:00
-- url     : https://prove2.me/theorems/0bd367bf-83cd-4681-8fe8-8e97af365b95
-- title:
--   Coords Product Refinement
-- statement:
--   Definitions and structural lemmas for Coords Product Refinement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CoordsProductRefinement.lean

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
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
namespace GlobalTheory.CompanionTheory.Ar.AddBlock
open TopologicalSpace Opposite
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X)
def val (V : X.Opens) (hV : genPt ξ ∈ V) : Γ(X, V) →+* Ω :=
  (X.presheaf.germ V (genPt ξ) hV ≫ Scheme.stalkClosedPointTo ξ).hom
variable {ξ}
section Core
variable {κ' : Type} (U : X.Opens) (hξ : genPt ξ ∈ U) (s : κ' → Ω) (i : κ')
def denoms : Set Γ(X, U) := {g | ∀ j, ∃ f, val ξ U hξ g * (s j / s i) = val ξ U hξ f}
def chartOpen : X.Opens := ⨆ g : denoms U hξ s i, X.basicOpen g.1
def trace : Set Γ(X, U) :=
  {f | ∃ (h : Ω) (j : κ'), (∀ l, ∃ e, h * s l = val ξ U hξ e) ∧ val ξ U hξ f = h * s j}
variable {U hξ s i}
end Core
end GlobalTheory.CompanionTheory.Ar.AddBlock
namespace GlobalTheory.CompanionTheory.Ar
end GlobalTheory.CompanionTheory.Ar


