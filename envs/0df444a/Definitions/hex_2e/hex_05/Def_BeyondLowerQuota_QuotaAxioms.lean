-- Prove2me | Definitions.hex_2e.hex_05.Def_BeyondLowerQuota_QuotaAxioms
-- name    : BeyondLowerQuota_QuotaAxioms
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:05:08.144692+00:00
-- url     : https://prove2.me/theorems/2e057a45-1d57-52f0-9ce0-585f025c73b7
-- title:
--   Definitions 1, 7, 8, 10 — EJR+, UQ, JUQ, JNQ, JUQ swaps and JNQ swaps
-- statement:
--   Let $W\subseteq C$.
--
--   **Definition 1 (EJR+).** $W$ satisfies EJR+ if there is no candidate $c\in C\setminus W$ and non-empty group $N'\subseteq N(c)$ with $|A_i\cap W|<\lfloor q(N')\rfloor$ for all $i\in N'$.
--
--   **Definition 7 (UQ).** $W$ satisfies upper quota if there is no selected candidate $c\in W$ with $|A_i\cap W|>\lceil q_c\rceil$ for all $i\in N(c)$.
--
--   **Definition 8 (JUQ).** $W$ satisfies justified upper quota if, whenever some $c\in W$ has $|A_i\cap W|>\lceil q_c\rceil$ for all $i\in N(c)$, there is no $d\in C\setminus W$ and nonempty $N'\subseteq N(d)$ with $|A_i\cap((W\cup\{d\})\setminus\{c\})|\le\lceil q(N')\rceil$ for all $i\in N'$. A **JUQ swap** replaces $c$ by $d$ for such a witness $(c,d,N')$.
--
--   **Definition 10 (JNQ).** $W$ satisfies justified near quota if there do not exist $c\in W$, $d\in C\setminus W$ and a non-empty $N'\subseteq N(d)$ with
--   $$|A_i\cap W|-q_c>\tfrac12\cdot\mathbf 1[d\notin A_i]\ \ \forall i\in N(c),\qquad q(N')-|A_i\cap W|>\tfrac12\cdot\mathbf 1[c\notin A_i]\ \ \forall i\in N'.$$
--   A **JNQ swap** replaces $c$ by $d$ for such a witness.
--
--   **Formalization Note** Quotas are real numbers; ceilings and floors are integer-valued. Satisfaction is compared as an integer (or real) with them.
-- source:
--   Baychkov, Lackner, Maly, Nardi, Peters, Beyond Lower Quota: Avoiding Overrepresentation in Multi-Winner Voting, arXiv:2606.19968v1, Definitions 1, 7, 8, 10, PDF pp. 5, 8, 15; JUQ swaps §3.3, PDF p. 11; JNQ swaps Corollary 15, PDF p. 16

import Mathlib
import Definitions.hex_ee.hex_32.Def_BeyondLowerQuota_Election

/-!
# EJR+, UQ, JUQ, JNQ and swaps (arXiv:2606.19968v1, Definitions 1, 7, 8, 10; §3.3)
-/

namespace BeyondLowerQuota

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

namespace Election

variable (E : Election V C)

/-- An **EJR+ violation** of `W ⊆ C` (Definition 1, printed p. 4, PDF p. 5): a candidate
`c ∈ C \ W` and a non-empty group `N' ⊆ N(c)` with `|A_i ∩ W| < ⌊q(N')⌋` for all `i ∈ N'`. -/
def IsEJRViolation (W : Finset C) (c : C) (N' : Finset V) : Prop :=
  c ∉ W ∧ N' ⊆ E.supporters c ∧ N'.Nonempty ∧ ∀ i ∈ N', (E.sat W i : ℤ) < ⌊E.quota N'⌋

/-- **Definition 1** (PDF p. 5). Given the target size `k`, a set `W ⊆ C` satisfies **EJR+** if
there is no candidate `c ∈ C \ W` and non-empty group `N' ⊆ N(c)` such that
`|A_i ∩ W| < ⌊q(N')⌋` for all `i ∈ N'`. -/
def EJRPlus (W : Finset C) : Prop := ∀ c N', ¬ E.IsEJRViolation W c N'

/-- `c ∈ W` causes an upper quota violation for `W`: `|A_i ∩ W| > ⌈q_c⌉` for all `i ∈ N(c)`
(Definition 7, printed p. 7, PDF p. 8). -/
def IsUQViolator (W : Finset C) (c : C) : Prop :=
  c ∈ W ∧ ∀ i ∈ E.supporters c, ⌈E.candQuota c⌉ < (E.sat W i : ℤ)

/-- **Definition 7** (PDF p. 8). A set `W ⊆ C` satisfies **upper quota (UQ)** if there is no
selected candidate `c ∈ W` with `|A_i ∩ W| > ⌈q_c⌉` for all `i ∈ N(c)`. -/
def UQ (W : Finset C) : Prop := ∀ c, ¬ E.IsUQViolator W c

/-- A **JUQ violation** of `W` witnessed by `c`, `d` and `N'` (Definition 8, PDF p. 8; §3.3,
PDF p. 11): `c ∈ W` with `|A_i ∩ W| > ⌈q_c⌉` for all `i ∈ N(c)`, `d ∈ C \ W`, and a nonempty
`N' ⊆ N(d)` with `|A_i ∩ ((W ∪ {d}) \ {c})| ≤ ⌈q(N')⌉` for all `i ∈ N'`. -/
def IsJUQWitness (W : Finset C) (c d : C) (N' : Finset V) : Prop :=
  E.IsUQViolator W c ∧ d ∉ W ∧ N' ⊆ E.supporters d ∧ N'.Nonempty ∧
    ∀ i ∈ N', (E.sat ((insert d W).erase c) i : ℤ) ≤ ⌈E.quota N'⌉

/-- **Definition 8** (PDF p. 8). Committee `W` satisfies **justified upper quota (JUQ)** if,
whenever there is a `c ∈ W` such that `|A_i ∩ W| > ⌈q_c⌉` for all `i ∈ N(c)`, then there exists
no `d ∈ C \ W` and nonempty `N' ⊆ N(d)` such that `|A_i ∩ ((W ∪ {d}) \ {c})| ≤ ⌈q(N')⌉` for all
`i ∈ N'`. -/
def JUQ (W : Finset C) : Prop := ∀ c d N', ¬ E.IsJUQWitness W c d N'

/-- A **JUQ swap** (§3.3, printed p. 10, PDF p. 11): `W'` arises from `W` by replacing `c` with `d`,
where the distinct pair `(c, d)` with `c ∈ W`, `d ∉ W`, together with some `N' ⊆ N(d)`,
witnesses a JUQ violation of `W`. -/
def JUQSwap (W W' : Finset C) : Prop :=
  ∃ c d N', E.IsJUQWitness W c d N' ∧ W' = (insert d W).erase c

/-- A **JNQ violation** of `W` witnessed by `c`, `d` and `N'` (Definition 10, printed p. 14,
PDF p. 15): `c ∈ W`, `d ∈ C \ W`, a non-empty `N' ⊆ N(d)`, with
`|A_i ∩ W| − q_c > 1/2 · 1[d ∉ A_i]` for all `i ∈ N(c)` and
`q(N') − |A_i ∩ W| > 1/2 · 1[c ∉ A_i]` for all `i ∈ N'`. -/
def IsJNQWitness (W : Finset C) (c d : C) (N' : Finset V) : Prop :=
  c ∈ W ∧ d ∉ W ∧ N' ⊆ E.supporters d ∧ N'.Nonempty ∧
    (∀ i ∈ E.supporters c,
      (1 / 2 : ℝ) * (if d ∉ E.A i then 1 else 0) < (E.sat W i : ℝ) - E.candQuota c) ∧
    ∀ i ∈ N', (1 / 2 : ℝ) * (if c ∉ E.A i then 1 else 0) < E.quota N' - (E.sat W i : ℝ)

/-- **Definition 10** (PDF p. 15). A set `W` satisfies **justified near quota (JNQ)** if there does
not exist a pair of candidates `c ∈ W` and `d ∈ C \ W` and a non-empty set of voters
`N' ⊆ N(d)` witnessing a JNQ violation (`IsJNQWitness`). -/
def JNQ (W : Finset C) : Prop := ∀ c d N', ¬ E.IsJNQWitness W c d N'

/-- A **JNQ swap** (Corollary 15, printed p. 15, PDF p. 16, "analogously to JUQ swaps"): `W'`
arises from `W` by replacing `c` with `d`, where `c ∈ W`, `d ∉ W` and some `N' ⊆ N(d)` witness a
JNQ violation of `W`. -/
def JNQSwap (W W' : Finset C) : Prop :=
  ∃ c d N', E.IsJNQWitness W c d N' ∧ W' = (insert d W).erase c

end Election

end BeyondLowerQuota


