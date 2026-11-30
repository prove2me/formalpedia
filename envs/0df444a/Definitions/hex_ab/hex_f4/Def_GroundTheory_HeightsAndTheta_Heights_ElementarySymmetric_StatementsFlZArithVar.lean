-- Prove2me | Definitions.hex_ab.hex_f4.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StatementsFlZArithVar
-- name    : GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StatementsFlZArithVar
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T10:16:51.870557+00:00
-- url     : https://prove2.me/theorems/abf4c280-7ee2-581c-aac7-6499ed1fe50b
-- title:
--   Statements Fl ZArith Var
-- statement:
--   Definitions and structural lemmas for Statements Fl ZArith Var, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/StatementsFlZArithVar.lean

import Mathlib
import Definitions.hex_8a.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ImportsAlt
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
open ReciprocityTheory.ChartRestriction.G.Geo
def FlZArithVar.Statement : Prop :=
  ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] [Nonempty Ψ] (N : ℕ), 2 ≤ N →
    IsArithVar (IndefiniteRowSideFullHecke.LowerBoundFree.Nine.FlZIdeal Ψ N) (IndefiniteRowSideFullHecke.LowerBoundFree.Nine.dimFl Ψ N + 1)
end GroundTheory.Heights₂.Heights.LowerBoundFree


