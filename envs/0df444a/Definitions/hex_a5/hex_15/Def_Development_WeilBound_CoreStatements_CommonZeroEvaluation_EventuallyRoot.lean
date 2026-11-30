-- Prove2me | Definitions.hex_a5.hex_15.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_EventuallyRoot
-- name    : Development_WeilBound_CoreStatements_CommonZeroEvaluation_EventuallyRoot
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T09:20:59.082917+00:00
-- url     : https://prove2.me/theorems/a515a9db-1570-486b-a7f5-bc532459ae9f
-- title:
--   Eventually Root
-- statement:
--   Definitions and structural lemmas for Eventually Root, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/EventuallyRoot.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Filter Topology
namespace ModelDimension.Alg
def HenselN (K : Type) [NormedField K] : Prop :=
  ∀ (h : K[X]) (α : K), (∀ k, ‖h.coeff k‖ ≤ 1) → ‖α‖ ≤ 1 → ‖h.eval α‖ < ‖h.derivative.eval α‖ ^ 2 →
    ∃ β, h.eval β = 0 ∧ ‖β - α‖ ≤ ‖h.eval α‖ / ‖h.derivative.eval α‖ ^ 2
variable {K : Type} [NormedField K]
end ModelDimension.Alg


