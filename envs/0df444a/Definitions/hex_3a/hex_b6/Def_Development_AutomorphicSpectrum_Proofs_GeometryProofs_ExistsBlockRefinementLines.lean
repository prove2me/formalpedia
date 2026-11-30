-- Prove2me | Definitions.hex_3a.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsBlockRefinementLines
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsBlockRefinementLines
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T12:02:25.380656+00:00
-- url     : https://prove2.me/theorems/3ab6f01c-e09d-46c7-93c3-363fb66d7ac9
-- title:
--   Exists Block Refinement Lines
-- statement:
--   Definitions and structural lemmas for Exists Block Refinement Lines, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsBlockRefinementLines.lean

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_d5.hex_53.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsJoinBlocksStatement
import Definitions.hex_e7.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineBundleGlobalGeneratorsStatement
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
namespace GlobalTheory.CompanionTheory.Ar.LinesDeg
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
abbrev joinJ {K I : Type} (J : K → Type) (J₂ : I → Type) : K ⊕ I → Type := Sum.elim J J₂
def joinY {K I : Type} {J : K → Type} {J₂ : I → Type} (y : (Σ k, J k) → Ω) (s : (Σ i, J₂ i) → Ω) :
    (Σ k, joinJ J J₂ k) → Ω
  | ⟨Sum.inl k, j⟩ => y ⟨k, j⟩
  | ⟨Sum.inr i, j⟩ => s ⟨i, j⟩
def joinFintype {K I : Type} {J : K → Type} {J₂ : I → Type} [∀ k, Fintype (J k)] [∀ i, Fintype (J₂ i)] :
    ∀ k, Fintype (joinJ J J₂ k)
  | Sum.inl k => inferInstanceAs (Fintype (J k))
  | Sum.inr i => inferInstanceAs (Fintype (J₂ i))
end GlobalTheory.CompanionTheory.Ar.LinesDeg
namespace GlobalTheory.CompanionTheory.Ar
end GlobalTheory.CompanionTheory.Ar


