-- Prove2me | Definitions.hex_f9.hex_89.Def_BeyondLowerQuota_EliminationRules
-- name    : BeyondLowerQuota_EliminationRules
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:08:07.302146+00:00
-- url     : https://prove2.me/theorems/f9894f4a-e34a-5ba2-a335-89ea7b6c1497
-- title:
--   Definition 9 (GJCR), the Upper Quota Elimination Rule and the Proportional Elimination Rule, with arbitrary tie-breaking
-- statement:
--   **GJCR (Definition 9).** Start from $W=\emptyset$; while EJR+ is violated, among all violations $(d,N')$ pick one maximizing $|N'|$ and add $d$; return $W$ once no violation remains.
--
--   **UQER (§3.4).** Start with $W_0=C$. At step $j$, among the candidates $c\in W_{j-1}$ with $|A_i\cap W_{j-1}|>\lceil q_c\rceil$ for all $i\in N(c)$, remove one with the fewest supporters. Stop at the first $j^*$ with $|W_{j^*}|=k$ or $W_{j^*}$ satisfying UQ; output $W_{j^*}$ in the first case and an arbitrary $W\subseteq W_{j^*}$ with $|W|=k$ in the second.
--
--   **Proportional Elimination Rule (§5).** Start from any GJCR outcome $W_0$. At step $j$, among the candidates $c\in W_{j-1}$ with $|A_i\cap W_{j-1}|>\lfloor q_c\rfloor$ for all $i\in N(c)$, remove one with the least approvals; when there is none, output $W^*=W_{j-1}$.
--
--   **Formalization Note** Ties are broken arbitrarily, so each rule is formalized by its set of runs (sequences of sets with a step relation); an outcome is the final set of some run.
-- source:
--   Baychkov, Lackner, Maly, Nardi, Peters, Beyond Lower Quota: Avoiding Overrepresentation in Multi-Winner Voting, arXiv:2606.19968v1, Definition 9 and §3.4, printed p. 12, PDF p. 13; §5, printed p. 16, PDF p. 17

import Mathlib
import Definitions.hex_2e.hex_05.Def_BeyondLowerQuota_QuotaAxioms

/-!
# GJCR, the Upper Quota Elimination Rule and the Proportional Elimination Rule
(arXiv:2606.19968v1, Definition 9 and §3.4, printed p. 12, PDF p. 13; §5, printed p. 16, PDF p. 17)

Ties are broken arbitrarily in all three rules; each rule is therefore formalized by the set of
its runs, and a statement about "the" outcome covers every tie-breaking.
-/

namespace BeyondLowerQuota

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

namespace Election

variable (E : Election V C)

/-- One step of **GJCR** (Definition 9, PDF p. 13): among all EJR+ violations of `W`, witnessed by a
candidate `d` and a non-empty `N' ⊆ N(d)`, pick one maximizing `|N'|` and add `d` to `W`. -/
def GJCRStep (W W' : Finset C) : Prop :=
  ∃ d N', E.IsEJRViolation W d N' ∧
    (∀ d' N'', E.IsEJRViolation W d' N'' → N''.card ≤ N'.card) ∧ W' = insert d W

/-- The outcomes of the **Greedy Justified Candidate Rule** (Definition 9, PDF p. 13): starting
from `W = ∅`, apply `GJCRStep` until no EJR+ violation remains, and return the final `W`. -/
def GJCROutcome (W : Finset C) : Prop :=
  ∃ (Ws : ℕ → Finset C) (r : ℕ), Ws 0 = ∅ ∧ (∀ j < r, E.GJCRStep (Ws j) (Ws (j + 1))) ∧
    E.EJRPlus (Ws r) ∧ W = Ws r

/-- The stopping condition of **UQER** (§3.4, PDF p. 13): `|W_j| = k` or `W_j` satisfies UQ. -/
def UQERStop (W : Finset C) : Prop := W.card = E.k ∨ E.UQ W

/-- One step of **UQER** (§3.4, PDF p. 13): among the candidates `c ∈ W_{j−1}` that cause a UQ
violation for `W_{j−1}`, remove one, `c_j`, with the fewest supporters `|N(c)|` (ties broken
arbitrarily). -/
def UQERStep (W W' : Finset C) : Prop :=
  ∃ c, E.IsUQViolator W c ∧
    (∀ c', E.IsUQViolator W c' → (E.supporters c).card ≤ (E.supporters c').card) ∧
    W' = W.erase c

/-- A run `W_0, W_1, …, W_{j*}` of **UQER** (§3.4, PDF p. 13): `W_0 = C`; `W_j = W_{j−1} \ {c_j}`
by `UQERStep`; `j*` is the first step at which `|W_{j*}| = k` or `W_{j*}` satisfies UQ. -/
def IsUQERRun (Ws : ℕ → Finset C) (jstar : ℕ) : Prop :=
  Ws 0 = Finset.univ ∧
    (∀ j < jstar, ¬ E.UQERStop (Ws j) ∧ E.UQERStep (Ws j) (Ws (j + 1))) ∧
    E.UQERStop (Ws jstar)

/-- The outcomes of **UQER** (§3.4, PDF p. 13): if `|W_{j*}| = k` the rule outputs `W_{j*}`;
otherwise (`W_{j*}` satisfies UQ) it outputs an arbitrary subset `W ⊆ W_{j*}` with `|W| = k`.
Both cases are `W ⊆ W_{j*}` with `|W| = k`. -/
def UQEROutcome (W : Finset C) : Prop :=
  ∃ (Ws : ℕ → Finset C) (jstar : ℕ), E.IsUQERRun Ws jstar ∧ W ⊆ Ws jstar ∧ W.card = E.k

/-- A candidate `c ∈ W` all of whose supporters are strictly above its lower quota,
`|A_i ∩ W| > ⌊q_c⌋` for all `i ∈ N(c)` (§5, PDF p. 17). -/
def IsPEREligible (W : Finset C) (c : C) : Prop :=
  c ∈ W ∧ ∀ i ∈ E.supporters c, ⌊E.candQuota c⌋ < (E.sat W i : ℤ)

/-- One step of the **Proportional Elimination Rule** (§5, PDF p. 17): among the eligible
candidates of `W_{j−1}`, remove one, `c_j`, with the least approvals (ties broken arbitrarily). -/
def PERStep (W W' : Finset C) : Prop :=
  ∃ c, E.IsPEREligible W c ∧
    (∀ c', E.IsPEREligible W c' → (E.supporters c).card ≤ (E.supporters c').card) ∧
    W' = W.erase c

/-- The outcomes `W*` of the **Proportional Elimination Rule** (§5, PDF p. 17): start from any
committee `W_0` output by GJCR, apply `PERStep` while an eligible candidate exists, and output the
set `W*` at which no candidate is eligible. -/
def PEROutcome (W : Finset C) : Prop :=
  ∃ W₀, E.GJCROutcome W₀ ∧ ∃ (Ws : ℕ → Finset C) (r : ℕ), Ws 0 = W₀ ∧
    (∀ j < r, E.PERStep (Ws j) (Ws (j + 1))) ∧ (∀ c, ¬ E.IsPEREligible (Ws r) c) ∧ W = Ws r

end Election

end BeyondLowerQuota


