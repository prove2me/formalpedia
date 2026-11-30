-- Prove2me | Definitions.hex_f3.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPlueckerRatioFieldEq
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPlueckerRatioFieldEq
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T08:57:37.406037+00:00
-- url     : https://prove2.me/theorems/f3353b47-c447-4eb4-a624-b347f9015946
-- title:
--   Statements Pluecker Ratio Field Eq
-- statement:
--   Definitions and structural lemmas for Statements Pluecker Ratio Field Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StatementsPlueckerRatioFieldEq.lean

import Mathlib
import Definitions.hex_6e.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_GenericMinors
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
def PlueckerRatioFieldEq.Statement : Prop :=
  ∀ (II : IntersectionSystem) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (K : Type) [Fintype K] (ι : K → Type)
    [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (E : Ψ → Type) [∀ τ, AddCommGroup (E τ)]
    [∀ τ, Module Ω (E τ)] (D : ComponentData II Ψ K ι Ω E) (Pl : PlueckerData D) (c : ∀ k, Pl.ιY k), (∀ k, Pl.yY ⟨k, c k⟩ ≠ 0) →
    IntermediateField.adjoin Ω (coneRatios Pl.yY c) =
      IntermediateField.adjoin Ω (Set.range (flagMinorRatio Ω Ψ D.N))
end GroundTheory.Heights₂.Heights.LowerBoundFree


