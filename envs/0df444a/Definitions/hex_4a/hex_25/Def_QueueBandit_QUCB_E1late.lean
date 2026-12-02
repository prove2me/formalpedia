-- Prove2me | Definitions.hex_4a.hex_25.Def_QueueBandit_QUCB_E1late
-- name    : QueueBandit_QUCB_E1late
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-01T15:02:20.360316+00:00
-- url     : https://prove2.me/theorems/4a25bd4f-155b-5501-a829-2100c86b0165
-- title:
--   Late-window good event $\mathcal E_1'$ (no sub-optimal exploit after $(K-1)w(t)$)
-- statement:
--   Let $w(t)=t^{1-1/\beta}$ and let $n_0(t)=\lfloor (K-1)\,w(t)\rfloor$. The **late-window good event** is
--   $$\mathcal E_1'=\Big\{\sum_{l=n_0(t)+1}^{t}\ \sum_{u\in[U]}\ \sum_{k\neq k^*_u} I_{uk}(l)=0\Big\},$$
--   the event that Q-UCB never schedules a sub-optimal server through Exploit in the slots $n_0(t)<l\le t$. Here $I_{uk}(l)$ indicates that server $k$ is assigned to queue $u$ by Exploit in slot $l$.
--
--   This is the event $\mathcal E_1$ of Krishnasamy et al. (Lemma 11) with the window $(w(t),t]$ shortened to $((K-1)w(t),t]$. With the original window, forced exploration need not give every link enough samples by slot $w(t)$ when $K$ is large, because the explore probability $\min\{1,3K\log^2 l/l\}$ is capped at $1$. The shortened window keeps the regenerative-cycle arguments of Lemmas 13–17 valid under the hypotheses of Theorem 5, since $(K-1)w(t)\le t/12$ there.
--
--   **Formalization Note** `lateStart K β t` is $n_0(t)$, and the event is `A.E1late I β t`.
-- source:
--   Krishnasamy, Sen, Johari and Shakkottai, Learning Unknown Service Rates in Queues: A Multi-Armed Bandit Approach, arXiv:1604.06377v4, p. 25, Lemma 11 (event E_1), window shortened from (w(t), t] to ((K-1)w(t), t]

import Mathlib
import Definitions.hex_81.hex_e5.Def_QueueBandit_QUCB_Algorithm1

namespace QueueBandit.QUCB

variable {U K : ℕ}

/-- The start `n₀ = ⌊(K − 1) w(t)⌋` of the late window used by the corrected event `ℰ₁'`. -/
noncomputable def lateStart (K : ℕ) (β : ℝ) (t : ℕ) : ℕ := ⌊((K : ℝ) - 1) * w β t⌋₊

/-- `ℰ₁' = {Σ_{(K−1)w(t) < l ≤ t} Σ_u Σ_{k ≠ k*_u} I_uk(l) = 0}`: no sub-optimal exploit schedule
in the slots `l` with `⌊(K − 1) w(t)⌋ < l ≤ t`. -/
def QUCBRule.E1late (A : QUCBRule U K) (I : Instance U K) (β : ℝ) (t : ℕ) : Set (Ω U K) :=
  {ω | ∑ l ∈ Finset.Ioc (lateStart K β t) t, ∑ u, ∑ k ∈ Finset.univ.filter (fun k => k ≠ I.kstar u),
      A.exploit I u k l ω = 0}

end QueueBandit.QUCB


