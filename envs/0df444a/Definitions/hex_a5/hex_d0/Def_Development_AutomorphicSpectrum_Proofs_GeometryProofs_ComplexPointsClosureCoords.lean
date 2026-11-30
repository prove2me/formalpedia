-- Prove2me | Definitions.hex_a5.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsClosureCoords
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsClosureCoords
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T09:28:51.665365+00:00
-- url     : https://prove2.me/theorems/a5d0f97d-ab9d-5338-b91a-7a5f4971db8f
-- title:
--   Complex Points Closure Coords
-- statement:
--   Definitions and structural lemmas for Complex Points Closure Coords, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ComplexPointsClosureCoords.lean

import Mathlib
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
import Definitions.hex_66.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsAtSmul
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca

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
namespace GlobalTheory.CompanionTheory.Ar.RootHt.ArchC
open GlobalTheory.CompanionTheory.Ar.RootHt.ArchB
section Values
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X}
variable {F : Type} [Field F] {z : Sp F ⟶ X}
end Values
section Coords
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X} {K : Type} [Fintype K] {J : K → Type}
  {y : (Σ k, J k) → Ω}
def segreRatio (c c' : (k : K) → J k) (v : (Σ k, J k) → ℂ) : ℂ := ∏ k, v ⟨k, c' k⟩ / v ⟨k, c k⟩
end Coords
end GlobalTheory.CompanionTheory.Ar.RootHt.ArchC


