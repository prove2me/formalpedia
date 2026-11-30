-- Prove2me | Definitions.hex_25.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsBdPtsNull
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsBdPtsNull
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T14:15:37.949188+00:00
-- url     : https://prove2.me/theorems/2588f829-305a-561f-9046-efec133ab7dc
-- title:
--   Statements Bd Pts Null
-- statement:
--   Definitions and structural lemmas for Statements Bd Pts Null, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StatementsBdPtsNull.lean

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
noncomputable section
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo
def BdPtsNull.Statement : Prop :=
  ∀ (II : IntersectionSystem) (Ψ : Type) [Fintype Ψ] (K : Type) [Fintype K] (ι : K → Type)
    [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (E : Ψ → Type) [∀ τ, AddCommGroup (E τ)]
    [∀ τ, Module Ω (E τ)] (D : ComponentData II Ψ K ι Ω E),
    IsPtsNull (mCoordIdeal D.y) D.n D.Bd
namespace Line
end Line
end GroundTheory.Heights₂.Heights.LowerBoundFree


