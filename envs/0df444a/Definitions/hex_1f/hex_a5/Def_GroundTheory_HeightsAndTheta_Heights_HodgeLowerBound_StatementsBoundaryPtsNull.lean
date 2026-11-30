-- Prove2me | Definitions.hex_1f.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsBoundaryPtsNull
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsBoundaryPtsNull
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T14:16:06.541469+00:00
-- url     : https://prove2.me/theorems/1fa51e0e-1d2e-5eed-b03a-b358ef3a11da
-- title:
--   Statements Boundary Pts Null
-- statement:
--   Definitions and structural lemmas for Statements Boundary Pts Null, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StatementsBoundaryPtsNull.lean

import Mathlib
import Definitions.hex_aa.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPtsBddConv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
def BoundaryPtsNull.Statement : Prop :=
  ∀ (II : IntersectionSystem) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (K : Type) [Fintype K] (ι : K → Type)
    [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (E : Ψ → Type) [∀ τ, AddCommGroup (E τ)]
    [∀ τ, Module Ω (E τ)] (D : ComponentData II Ψ K ι Ω E),
    IsPtsNull (mCoordIdeal D.y) D.n D.Bd
namespace Line
end Line
end GroundTheory.Heights₂.Heights.LowerBoundFree


