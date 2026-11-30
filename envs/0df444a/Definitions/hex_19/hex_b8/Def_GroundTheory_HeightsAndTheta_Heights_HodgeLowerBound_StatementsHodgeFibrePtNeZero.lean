-- Prove2me | Definitions.hex_19.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHodgeFibrePtNeZero
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHodgeFibrePtNeZero
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T11:31:35.512228+00:00
-- url     : https://prove2.me/theorems/19b8ba1e-f3ea-400b-b7fb-3c14e05b368e
-- title:
--   Statements Hodge Fibre Pt Ne Zero
-- statement:
--   Definitions and structural lemmas for Statements Hodge Fibre Pt Ne Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StatementsHodgeFibrePtNeZero.lean

import Mathlib
import Definitions.hex_e8.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PlueckerCoordinates_IsHodgeFibrePt
import Definitions.hex_ef.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PlueckerCoordinates_MuLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree
open ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
def HodgeFibrePtNeZero.Statement : Prop :=
  ∀ (II : IntersectionSystem) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (K : Type) [Fintype K] (ι : K → Type)
    [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (E : Ψ → Type) [∀ τ, AddCommGroup (E τ)]
    [∀ τ, Module Ω (E τ)] (D : ComponentDataHodge II Ψ K ι Ω E) (P : PlueckerData D) (τ : Ψ)
    (z : (Σ k, ι k) → ℂ) (wF : Fin (P.M τ (jIdx D)) → ℂ) (wW : Fin (P.M τ (lastIdx D)) → ℂ),
    z ∈ mcPts (mCoordIdeal D.y) → IsHodgeFibrePt P τ z wF wW → (∃ m, wF m ≠ 0) ∧ ∃ m, wW m ≠ 0
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree


