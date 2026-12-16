-- Prove2me | Definitions.hex_43.hex_6b.Def_AdaptiveRefresh_Main_Reduction_SchedulerReconciliationScan
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerReconciliationScan
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-16T00:11:02.684563+00:00
-- url     : https://prove2.me/theorems/436b057a-91bb-5e08-a080-a921ce1526a9
-- title:
--   Reconciliation log cursor and edge projection
-- statement:
--   Describe the scheduler state while it visits the decoded write log and maps a child edge back to its parent vertices.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_ca.hex_c7.Def_AdaptiveRefresh_Main_Reduction_SchedulerIndexedReconciliation

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

def projectLedgerEdge (parents : List ℕ) (edge : Edge) : Option Edge := do
  let u ← parents[edge.u]?
  let v ← parents[edge.v]?
  if u = v then none else some {edge with u := u,v := v}

def ReconcileLogCursor (bits height stride : ℕ) (words : List ℕ) (s : ArithmeticState) : Prop :=
  s.halted = false ∧ s.nr 8 = 0 ∧ s.nr 2 = bits ∧ s.nr 39 = height ∧ s.nr 41 = stride ∧
  s.nr 40 = s.nr 35+words.length*stride ∧
  (∀ i : Fin words.length, s.nm (s.nr 35+i.val*stride) = words[i]) ∧
  ∃ first : ℕ, s.nr 35 = ledgerLogAddress bits (s.nr 56) first

end AdaptiveRefresh.Main.Reduction


