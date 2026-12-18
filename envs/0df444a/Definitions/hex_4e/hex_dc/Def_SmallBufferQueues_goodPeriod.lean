-- Prove2me | Definitions.hex_4e.hex_dc.Def_SmallBufferQueues_goodPeriod
-- name    : SmallBufferQueues_goodPeriod
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-17T21:54:17.333372+00:00
-- url     : https://prove2.me/theorems/4edcd549-23e2-5951-9405-dc208e463a07
-- title:
--   Good period for the buffered queue stability argument
-- statement:
--   In a period of $T$ steps starting at $s$, a server is busy when its buffer contains a packet immediately before processing. For a tolerance $\delta$, the period is good when three empirical bounds hold.
--
--   1. Queue $i$ receives at most $\lambda_i l+\delta T$ arrivals in each subinterval of length $l$.
--   2. Any server $j$ busy for at least half of the steps completes at least $(\mu_j/2-\delta)T$ services.
--   3. Each queue's period regret satisfies
--   $$
--   R_i(s,T)\le\delta T.
--   $$
--
--   These events isolate the deterministic service accounting from the probability estimates.
-- source:
--   Abel et al., https://arxiv.org/pdf/2502.08898v2, pp. 5–6, Conditions 1–3.

import Definitions.hex_11.hex_7f.Def_SmallBufferQueues_regret

namespace SmallBufferQueues
open Classical

/-- Occupancy at the service stage, after admissions. -/
def busy {n m : ℕ} (S : System n m) (x : State n m) (ξ : Noise n m) (a : Fin n → Fin m)
    (j : Fin m) : Prop := x.buf j = true ∨ ∃ i, accepted S x ξ a i ∧ a i = j

/-- Conditions 1–3 in Abel et al., pp. 5–6. -/
def goodPeriod {n m : ℕ} (S : System n m) (π : Policy n m) (x : State n m)
    (s T : ℕ) (δ : ℝ) (ω : ℕ → Noise n m) : Prop :=
  let work := fun u j => busy S (traj S π x ω (s+u)) (ω (s+u)) (choices S π ω (s+u)) j
  (∀ i v l, v+l ≤ T →
    (((Finset.range l).filter fun u => arrives S (ω (s+v+u)) i).card : ℝ) ≤ S.lam i*l + δ*T) ∧
  (∀ j, (T : ℝ)/2 ≤ ((Finset.range T).filter fun u => work u j).card →
    (S.mu j/2 - δ)*T ≤ ((Finset.range T).filter fun u => work u j ∧ served S (ω (s+u)) j).card) ∧
  (∀ i, regret S π x i s T ω ≤ δ*T)

end SmallBufferQueues


