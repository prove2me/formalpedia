-- Prove2me | Definitions.hex_fb.hex_33.Def_SmallBufferQueues_State
-- name    : SmallBufferQueues_State
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:16:31.707489+00:00
-- url     : https://prove2.me/theorems/fb33c09b-2b1f-5d43-bcac-0f2b8b2bc8c4
-- title:
--   System state: queue lengths, buffer occupancies, and the number of packets in the system
-- statement:
--   The state at the start of a step: the number $N_i$ of packets at each queue and whether each server's single-packet buffer is full. The empty system has no packets anywhere. The number of packets in the system (Definition 1: "waiting to be sent or served") is $\sum_i N_i+\#\{j: \text{buffer } j \text{ full}\}$.
-- source:
--   Abel et al., Learning in Strategic Queuing Systems with Small Buffers, arXiv:2502.08898v2, Section 2 (Model) and Definition 1, p. 4

import Mathlib

/-!
arXiv:2502.08898v2, Section 2 (Model) and Definition 1, p. 4: the state of the system.
-/

namespace SmallBufferQueues

/-- The state of the system at the start of a time step: the number of packets `queue i` waiting at
each queue and whether the single-packet buffer `buf j` of each server is full. -/
structure State (n m : ℕ) where
  /-- Number of packets waiting at queue `i`. -/
  queue : Fin n → ℕ
  /-- `true` iff the buffer of server `j` holds a packet. -/
  buf : Fin m → Bool

/-- The empty system: no packet in any queue or buffer. -/
def State.empty (n m : ℕ) : State n m := ⟨fun _ => 0, fun _ => false⟩

/-- The number of packets in the system, "waiting to be sent or served" (Definition 1, p. 4):
the packets in the queues plus the packets in the buffers. -/
def State.packets {n m : ℕ} (x : State n m) : ℕ :=
  ∑ i, x.queue i + ∑ j, if x.buf j then 1 else 0

end SmallBufferQueues


