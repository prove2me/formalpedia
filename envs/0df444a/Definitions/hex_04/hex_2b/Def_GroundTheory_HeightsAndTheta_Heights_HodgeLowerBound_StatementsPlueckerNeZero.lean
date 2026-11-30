-- Prove2me | Definitions.hex_04.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPlueckerNeZero
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPlueckerNeZero
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T08:22:31.013818+00:00
-- url     : https://prove2.me/theorems/042bd398-977c-40ba-b840-27169f75f84c
-- title:
--   Statements Pluecker Ne Zero
-- statement:
--   Definitions and structural lemmas for Statements Pluecker Ne Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StatementsPlueckerNeZero.lean

import Mathlib
import Definitions.hex_83.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPlueckerArith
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
def PlueckerNeZero.Statement : Prop :=
  ∀ (II : IntersectionSystem) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (K : Type) [Fintype K] (ι : K → Type)
    [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (E : Ψ → Type) [∀ τ, AddCommGroup (E τ)]
    [∀ τ, Module Ω (E τ)] (D : ComponentData II Ψ K ι Ω E) (Pl : PlueckerData D)
    (τ : Ψ) (i : Fin (D.N - 1)), ∃ m, Pl.pluecker τ i m ≠ 0
end GroundTheory.Heights₂.Heights.LowerBoundFree


