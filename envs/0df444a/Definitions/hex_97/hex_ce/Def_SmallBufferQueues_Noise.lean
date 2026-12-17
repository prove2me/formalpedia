-- Prove2me | Definitions.hex_97.hex_ce.Def_SmallBufferQueues_Noise
-- name    : SmallBufferQueues_Noise
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:16:31.040581+00:00
-- url     : https://prove2.me/theorems/97ce631d-bd66-5023-8aa3-3bfeae4631b2
-- title:
--   The randomness of one time step (arrival, service, tie-break and private uniforms)
-- statement:
--   The randomness of one time step is a family of numbers in $[0,1]$: one per queue for its arrival (a packet arrives iff the number is below $\lambda_i$), one per server for its processing attempt (success iff below $\mu_j$), one per (server, queue) pair giving the queue's tie-break priority at that server (a server accepts the sender of smallest priority, i.e. one chosen uniformly at random), and one private number per queue for randomized sending policies.
-- source:
--   Abel et al., Learning in Strategic Queuing Systems with Small Buffers, arXiv:2502.08898v2, Section 2 (Model), p. 4

import Mathlib

/-!
arXiv:2502.08898v2, Section 2 (Model), p. 4: the randomness of one time step.
-/

namespace SmallBufferQueues

open scoped unitInterval

/-- The randomness of one time step, as a family of numbers in `[0,1]` indexed by
`Fin n ⊕ Fin m ⊕ (Fin m × Fin n) ⊕ Fin n`:
* `inl i` — the uniform variable deciding whether a packet arrives at queue `i`
  (it arrives iff the variable is `< λ_i`, so `B_i^t ∼ Bern(λ_i)`);
* `inr (inl j)` — the uniform variable deciding whether server `j`'s processing succeeds
  (iff `< µ_j`);
* `inr (inr (inl (j, i)))` — the priority of queue `i` at server `j`; a server accepts the sender of
  smallest priority, which realizes "one of the received packets, chosen uniformly at random";
* `inr (inr (inr i))` — the private random number of queue `i` (randomized sending policies).

Formalization Note: under the uniform law (`SmallBufferQueues.pathLaw`) all these variables are
independent, across indices and across steps. -/
abbrev Noise (n m : ℕ) : Type := (Fin n ⊕ Fin m ⊕ (Fin m × Fin n) ⊕ Fin n) → I

/-- The arrival variable of queue `i`. -/
def Noise.arrU {n m : ℕ} (ξ : Noise n m) (i : Fin n) : ℝ := (ξ (Sum.inl i) : ℝ)

/-- The service variable of server `j`. -/
def Noise.srvU {n m : ℕ} (ξ : Noise n m) (j : Fin m) : ℝ := (ξ (Sum.inr (Sum.inl j)) : ℝ)

/-- The tie-break priority of queue `i` at server `j`. -/
def Noise.prioU {n m : ℕ} (ξ : Noise n m) (j : Fin m) (i : Fin n) : ℝ :=
  (ξ (Sum.inr (Sum.inr (Sum.inl (j, i)))) : ℝ)

/-- The private random numbers of the queues (the policies' own randomization). -/
def Noise.privU {n m : ℕ} (ξ : Noise n m) : Fin n → I := fun i => ξ (Sum.inr (Sum.inr (Sum.inr i)))

end SmallBufferQueues


