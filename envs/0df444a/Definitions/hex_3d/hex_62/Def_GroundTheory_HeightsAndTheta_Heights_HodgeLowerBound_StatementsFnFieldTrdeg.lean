-- Prove2me | Definitions.hex_3d.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFnFieldTrdeg
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFnFieldTrdeg
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T12:23:14.916729+00:00
-- url     : https://prove2.me/theorems/3d6232ca-9c30-4336-bf66-283003c294e5
-- title:
--   Statements Fn Field Trdeg
-- statement:
--   Definitions and structural lemmas for Statements Fn Field Trdeg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StatementsFnFieldTrdeg.lean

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
def FnFieldTrdeg.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] (y : (Σ k, ι k) → Ω)
    (d : ℕ), Birational y → IsArithVar (mCoordIdeal y) (d + 1) → Algebra.trdeg ℤ Ω = d
end GroundTheory.Heights₂.Heights.LowerBoundFree


