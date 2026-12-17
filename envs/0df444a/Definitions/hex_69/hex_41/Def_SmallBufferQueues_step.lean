-- Prove2me | Definitions.hex_69.hex_41.Def_SmallBufferQueues_step
-- name    : SmallBufferQueues_step
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:17:45.597739+00:00
-- url     : https://prove2.me/theorems/6941547c-e4fd-5f59-a467-a8c8aac3232d
-- title:
--   One time step of the queuing system with single-packet buffers
-- statement:
--   One step (Section 2, steps 1–3): packets arrive; every queue holding a packet sends one to its chosen server; a server whose buffer is full rejects all received packets, otherwise it places the tie-break winner (uniform among its senders) in its buffer and rejects the rest; rejected packets return to their queues; then every occupied buffer is processed and emptied iff processing succeeds (probability $\mu_j$). Also defined: the counterfactual reward $r_{ij}=1$ iff queue $i$ holds a packet and, had it sent to server $j$ (other choices and the step's randomness unchanged), its packet would have been placed in $j$'s buffer; and acceptance of the packet actually sent (reward 1, bandit feedback).
-- source:
--   Abel et al., Learning in Strategic Queuing Systems with Small Buffers, arXiv:2502.08898v2, Section 2 (Model), steps 1-3, p. 4

import Mathlib
import Definitions.hex_51.hex_41.Def_SmallBufferQueues_System
import Definitions.hex_97.hex_ce.Def_SmallBufferQueues_Noise
import Definitions.hex_fb.hex_33.Def_SmallBufferQueues_State

/-!
arXiv:2502.08898v2, Section 2 (Model), steps 1–3, p. 4: the dynamics of one time step.
-/

namespace SmallBufferQueues

open Classical

variable {n m : ℕ}

/-- A packet arrives at queue `i` in this step (`B_i^t = 1`). -/
def arrives (S : System n m) (ξ : Noise n m) (i : Fin n) : Prop := ξ.arrU i < S.lam i

/-- Server `j`'s processing attempt in this step succeeds. -/
def served (S : System n m) (ξ : Noise n m) (j : Fin m) : Prop := ξ.srvU j < S.mu j

/-- The arrival vector of the step, as seen by the queues. -/
noncomputable def arrivalVec (S : System n m) (ξ : Noise n m) : Fin n → Bool :=
  fun i => decide (arrives S ξ i)

/-- Queue lengths after the arrivals of the step (step 1). -/
noncomputable def afterArrival (S : System n m) (x : State n m) (ξ : Noise n m) (i : Fin n) : ℕ :=
  x.queue i + if arrives S ξ i then 1 else 0

/-- Queue `i` holds at least one packet after arrival, so it sends one packet (step 1). -/
def sends (S : System n m) (x : State n m) (ξ : Noise n m) (i : Fin n) : Prop :=
  0 < afterArrival S x ξ i

/-- At server `j`, queue `i` beats queue `i'` in the uniform tie-break: smaller priority, ties
(a null event) broken by the smaller index. -/
def beats (ξ : Noise n m) (j : Fin m) (i i' : Fin n) : Prop :=
  ξ.prioU j i < ξ.prioU j i' ∨ (ξ.prioU j i = ξ.prioU j i' ∧ i < i')

/-- The (counterfactual) reward `r_{ij}`: queue `i` holds a packet, and had it sent that packet to
server `j` (every other queue's choice `a` and the step's randomness unchanged), the packet would have
been placed in `j`'s buffer: the buffer is empty (step 2(i)) and `i` wins the tie-break against every
other queue sending to `j` (step 2(ii)). -/
def wouldAccept (S : System n m) (x : State n m) (ξ : Noise n m) (a : Fin n → Fin m)
    (i : Fin n) (j : Fin m) : Prop :=
  sends S x ξ i ∧ x.buf j = false ∧
    ∀ i', i' ≠ i → sends S x ξ i' → a i' = j → beats ξ j i i'

/-- Queue `i`'s packet is placed in the buffer of the server `a i` it was sent to (reward 1). -/
def accepted (S : System n m) (x : State n m) (ξ : Noise n m) (a : Fin n → Fin m) (i : Fin n) :
    Prop :=
  wouldAccept S x ξ a i (a i)

/-- One time step (p. 4) from state `x`, with step randomness `ξ` and server choices `a`
(`a i` is used only if queue `i` sends): arrivals; every queue holding a packet sends one to `a i`;
a server with a full buffer rejects all, otherwise it places the tie-break winner in its buffer and
rejects the rest; rejected packets return to their queues; then every occupied buffer is processed
and emptied iff the processing succeeds (probability `µ_j`). -/
noncomputable def step (S : System n m) (x : State n m) (ξ : Noise n m) (a : Fin n → Fin m) :
    State n m where
  queue i := afterArrival S x ξ i - if accepted S x ξ a i then 1 else 0
  buf j := (x.buf j || decide (∃ i, accepted S x ξ a i ∧ a i = j)) && !decide (served S ξ j)

end SmallBufferQueues


