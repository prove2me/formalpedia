-- Prove2me | Definitions.hex_65.hex_6f.Def_ALCS_Definitions
-- name    : ALCS_Definitions
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T19:57:27.244751+00:00
-- url     : https://prove2.me/theorems/656fc657-a3c8-599b-a91a-96dd5facf58f
-- title:
--   Definitions
-- statement:
--   Definitions and structural lemmas for Definitions, from Frederic Marbach (frederic-marbach/alcs; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Continuity of solutions to abstract linear control systems development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Definitions.lean

module
public import Definitions.hex_b8.hex_b5.Def_ALCS_Background_Semigroup
public import Definitions.hex_3f.hex_fe.Def_ALCS_Background_Lp
set_option autoImplicit true
@[expose] public section
@[expose] public section
open MeasureTheory Filter Topology
open scoped ENNReal
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace 𝕜 U]
structure ALCS (𝕜 : Type*) (X : Type*) (U : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup U] [NormedSpace 𝕜 U]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] extends C0Semigroup 𝕜 X where
  /-- the input maps `Φ t : L^p(ℝ₊; U) → X` -/
  Φ : ℝ → Lp U p muPlus →L[𝕜] X
  /-- composition property `eq:composition`: `Φ (τ + t) (u ⋄_τ v) = T t (Φ τ u) + Φ t v`,
  where `w` is any input representing `u ⋄_τ v` -/
  composition : ∀ τ t : ℝ, 0 ≤ τ → 0 ≤ t → ∀ u v w : Lp U p muPlus,
    (⇑w =ᵐ[muPlus] concat τ ⇑u ⇑v) → Φ (τ + t) w = T t (Φ τ u) + Φ t v
namespace ALCS
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (S : ALCS 𝕜 X U p)
def IsZeroClass : Prop :=
  Tendsto (fun t => ‖S.Φ t‖) (𝓝[≥] 0) (𝓝 0)
end ALCS


