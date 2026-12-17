-- Prove2me | Definitions.hex_e2.hex_16.Def_SmallBufferQueues_Policy
-- name    : SmallBufferQueues_Policy
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:17:48.037634+00:00
-- url     : https://prove2.me/theorems/e2164b04-6a3a-5075-9767-7b5cf738afd9
-- title:
--   Non-anticipating randomized sending policy (learning algorithms, coordinated schedules)
-- statement:
--   A sending policy chooses at every step $t$, for every queue, the server to which the queue sends its packet (if it holds one). The choice may depend on all the randomness of steps $0,\dots,t-1$ (hence on the full history of states, choices and feedback), on the arrivals of step $t$ and on the queues' private random numbers of step $t$, but not on the step's service outcomes or tie-break. This contains every bandit- or full-feedback learning algorithm run by the queues and every fully coordinated schedule. A policy is measurable if each step's choice is a measurable function of its inputs.
-- source:
--   Abel et al., Learning in Strategic Queuing Systems with Small Buffers, arXiv:2502.08898v2, Sections 2-3, pp. 4-5

import Mathlib
import Definitions.hex_97.hex_ce.Def_SmallBufferQueues_Noise

/-!
arXiv:2502.08898v2, Sections 2–3, pp. 4–5: the queues' (learning) sending policies, and the fully
coordinated schedules of Lemma 1.
-/

namespace SmallBufferQueues

open scoped unitInterval

/-- A non-anticipating randomized sending policy (a schedule) of the `n` queues. At step `t` it
chooses, for every queue, the server `choose t past arr priv i` to which queue `i` sends its packet
(used only when queue `i` holds a packet). The choice may depend on the entire randomness of steps
`0, …, t-1` (`past`; hence on the whole history of states, choices and feedback of every queue), on
the arrivals of step `t` (`arr`), and on the queues' private random numbers of step `t` (`priv`),
but not on the step's service outcomes or tie-break priorities.

Formalization Note: this class contains every bandit- or full-feedback learning algorithm of the
queues (each queue's choice a function of its own observations and private randomness) and every
fully coordinated schedule (Lemma 1). Every queue that holds a packet sends it: no packet is held
back. -/
structure Policy (n m : ℕ) where
  /-- The server chosen for each queue at step `t`. -/
  choose : (t : ℕ) → (Fin t → Noise n m) → (Fin n → Bool) → (Fin n → I) → Fin n → Fin m

/-- The policy is a measurable function of its inputs at every step (a randomized algorithm). -/
def Policy.IsMeasurable {n m : ℕ} (π : Policy n m) : Prop :=
  ∀ t : ℕ, Measurable (fun z : (Fin t → Noise n m) × (Fin n → Bool) × (Fin n → I) =>
    π.choose t z.1 z.2.1 z.2.2)

end SmallBufferQueues


