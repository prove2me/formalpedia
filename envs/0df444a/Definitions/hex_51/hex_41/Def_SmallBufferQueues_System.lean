-- Prove2me | Definitions.hex_51.hex_41.Def_SmallBufferQueues_System
-- name    : SmallBufferQueues_System
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:16:29.455384+00:00
-- url     : https://prove2.me/theorems/51415597-67d8-5e48-baa3-81251e7e7543
-- title:
--   Queuing system parameters: arrival probabilities λ_i and service probabilities µ_j
-- statement:
--   A system of $n$ queues and $m$ servers (Section 2): queue $i$ receives a packet in each step with probability $\lambda_i\in[0,1]$, and server $j$ succeeds in processing the packet in its buffer with probability $\mu_j\in[0,1]$.
-- source:
--   Abel et al., Learning in Strategic Queuing Systems with Small Buffers, arXiv:2502.08898v2, Section 2 (Model), p. 4

import Mathlib

/-!
Abel, Kolumbus, Martín Duque, Palma Foster and Tardos, *Learning in Strategic Queuing Systems
with Small Buffers*, arXiv:2502.08898v2, Section 2 (Model), p. 4.
-/

namespace SmallBufferQueues

/-- Parameters of the queuing system of Section 2 (p. 4): `n` queues and `m` servers; queue `i`
receives a packet in each step with probability `lam i` (`λ_i`), and server `j` succeeds in
processing the packet in its buffer with probability `mu j` (`µ_j`). Both are probabilities.

Formalization Note: queues are `Fin n`, servers `Fin m`; `n = 0` or `m = 0` is allowed (the paper
does not exclude it). -/
structure System (n m : ℕ) where
  /-- Arrival probability `λ_i` of queue `i`. -/
  lam : Fin n → ℝ
  /-- Service (processing-success) probability `µ_j` of server `j`. -/
  mu : Fin m → ℝ
  lam_nonneg : ∀ i, 0 ≤ lam i
  lam_le_one : ∀ i, lam i ≤ 1
  mu_nonneg : ∀ j, 0 ≤ mu j
  mu_le_one : ∀ j, mu j ≤ 1

end SmallBufferQueues


