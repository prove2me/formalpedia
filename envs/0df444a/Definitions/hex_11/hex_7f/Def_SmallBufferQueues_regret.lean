-- Prove2me | Definitions.hex_11.hex_7f.Def_SmallBufferQueues_regret
-- name    : SmallBufferQueues_regret
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:21:00.754556+00:00
-- url     : https://prove2.me/theorems/117f519c-cbf8-5c71-9378-5d55795af33e
-- title:
--   Regret of a queue over a period (Condition 3)
-- statement:
--   The regret of queue $i$ over the $T$ steps $s,\dots,s+T-1$: $\max_j \sum_t r_{ij}(t)-\sum_t r_{i,a_i(t)}(t)$, both sums over the steps of the period in which queue $i$ has a packet to send, where $r_{ij}(t)$ is the counterfactual reward (1 iff the packet would have been placed in server $j$'s buffer) and $a_i(t)$ the server actually chosen.
-- source:
--   Abel et al., Learning in Strategic Queuing Systems with Small Buffers, arXiv:2502.08898v2, Condition 3, p. 5, and p. 7

import Mathlib
import Definitions.hex_ba.hex_0c.Def_SmallBufferQueues_traj

/-!
arXiv:2502.08898v2, Condition 3 (p. 5) and p. 7: the regret of a queue over a period.
-/

namespace SmallBufferQueues

open Classical

variable {n m : ℕ}

/-- The regret of queue `i` over the period of `T` steps `s, s+1, …, s+T-1` on the path `ω`:
`max_j Σ_t r_{ij}(t) − Σ_t r_{i,a_i(t)}(t)`, both sums over the steps of the period in which
queue `i` has a packet to send, where `r_{ij}(t) = 1` iff the packet would have been placed in
server `j`'s buffer had it been sent to `j` (`wouldAccept`), and `a_i(t)` is the server actually
chosen. Steps without a packet contribute to neither sum (`wouldAccept` requires `sends`).

Formalization Note: the maximum over servers is the `ℕ`-valued `Finset.sup` (equal to `0` when
`m = 0`). -/
noncomputable def regret (S : System n m) (π : Policy n m) (x₀ : State n m) (i : Fin n) (s T : ℕ)
    (ω : ℕ → Noise n m) : ℝ :=
  ((Finset.univ.sup fun j : Fin m =>
      ((Finset.range T).filter fun u =>
        wouldAccept S (traj S π x₀ ω (s + u)) (ω (s + u)) (choices S π ω (s + u)) i j).card : ℕ) : ℝ)
  - (((Finset.range T).filter fun u =>
        accepted S (traj S π x₀ ω (s + u)) (ω (s + u)) (choices S π ω (s + u)) i).card : ℝ)

end SmallBufferQueues


