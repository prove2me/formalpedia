-- Prove2me | Definitions.hex_e5.hex_ec.Def_PriorAgnosticIC_IsTemporalBelief
-- name    : PriorAgnosticIC_IsTemporalBelief
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:56:21.798385+00:00
-- url     : https://prove2.me/theorems/e5ecaa81-866f-5358-aa40-7f88a504bf58
-- title:
--   Definition 3.2 — temporal belief $\mathcal D\in\Delta([T])$
-- statement:
--   A temporal belief is a probability vector $\mathcal D$ on the rounds $[T]$: $\mathcal D(t)\ge 0$ and $\sum_t \mathcal D(t)=1$; $\mathcal D^i(t)$ is agent $i$'s belief that she arrives in round $t$.
-- source:
--   Ramalingam, Bastani, Roth, Prior-Agnostic Incentive-Compatible Exploration, arXiv:2602.20465v1, Definition 3.2, p. 6 (PDF 6)

import Mathlib

set_option autoImplicit false

namespace PriorAgnosticIC

/-- A **temporal belief** `D ∈ Δ([T])`: a probability vector on the rounds `Fin T`
(`D t` = the agent's belief that she arrives in round `t`).

arXiv:2602.20465v1, Definition 3.2, p. 6 (PDF 6). -/
def IsTemporalBelief {T : ℕ} (D : Fin T → ℝ) : Prop :=
  (∀ t, 0 ≤ D t) ∧ ∑ t, D t = 1

end PriorAgnosticIC


