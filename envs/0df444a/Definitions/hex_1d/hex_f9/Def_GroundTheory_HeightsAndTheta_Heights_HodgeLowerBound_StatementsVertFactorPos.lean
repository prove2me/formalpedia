-- Prove2me | Definitions.hex_1d.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsVertFactorPos
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsVertFactorPos
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T14:06:44.259052+00:00
-- url     : https://prove2.me/theorems/1df94bd2-fed4-5644-9a93-34ad0cabe664
-- title:
--   Statements Vert Factor Pos
-- statement:
--   Definitions and structural lemmas for Statements Vert Factor Pos, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StatementsVertFactorPos.lean

import Mathlib
import Definitions.hex_e5.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsStokesGeo
import Theorems.hex_d3.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_isVerticalDivisorAt_line_082a519f87bf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
def VertFactorPos.Statement : Prop :=
  ∀ (II : IntersectionSystem) (Ψ : Type) [Fintype Ψ] (K : Type) [Fintype K] (ι : K → Type)
    [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (E : Ψ → Type) [∀ τ, AddCommGroup (E τ)]
    [∀ τ, Module Ω (E τ)] (D : ComponentData II Ψ K ι Ω E) (p : ℕ),
    p ∈ D.S → ∀ z ∈ mcPts (mCoordIdeal D.y), 0 < D.vertFactor p z
namespace Line
def lineDataVert : ComponentData zeroSystem Unit Unit (PBlk 2) Ω (fun _ => Fin 2 → Ω) :=
  { lineDataZero with
    S := {2}
    S_prime := fun p hp => by rw [Finset.mem_singleton.1 hp]; exact Nat.prime_two
    vdeg := fun _ => 0
    vnum := fun p => C (p : ℤ)
    vden := fun _ => 1
    vertical := fun p hp => isVerticalDivisorAt_line (by rw [Finset.mem_singleton.1 hp]; norm_num) }
end Line
end GroundTheory.Heights₂.Heights.LowerBoundFree


