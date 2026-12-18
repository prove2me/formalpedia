-- Prove2me | Definitions.hex_ee.hex_32.Def_BeyondLowerQuota_Election
-- name    : BeyondLowerQuota_Election
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:02:46.547082+00:00
-- url     : https://prove2.me/theorems/ee32899d-c669-564f-9ada-e49674eb5377
-- title:
--   Approval-based instances $(A,k)$, supporters $N(c)$, satisfaction, the quota $q(N')=k|N'|/n$, voting rules, exhaustiveness and refinement
-- statement:
--   An **instance** $(A,k)$ has a finite set of voters $N$ ($n=|N|$), a finite set of candidates $C$ ($m=|C|$), an approval ballot $A_i\subseteq C$ for every voter, and a target committee size $k\in[m]$, i.e. $1\le k\le m$. Every candidate $c$ has at least one supporter: $n_c=|N(c)|>0$ where $N(c)=\{i\in N: c\in A_i\}$. The satisfaction of voter $i$ with a set $W\subseteq C$ is $|A_i\cap W|$.
--
--   The **quota** of a group $N'\subseteq N$ is $q(N')=k|N'|/n$, and $q_c=q(N(c))$. It always uses the target size $k$, not the size of the committee under discussion. $\lceil q(N')\rceil$ is the upper quota and $\lfloor q(N')\rfloor$ the lower quota.
--
--   A **voting rule** $F$ maps every instance to a nonempty set of committees $W\subseteq C$ with $|W|\le k$. It is **exhaustive** if it only returns committees of size $k$, and $F$ is a **refinement** of $G$ if $F(A,k)\subseteq G(A,k)$ for all inputs.
--
--   **Formalization Note** The paper takes $N=[n]$ and $C=\bigcup_i A_i$; here voters and candidates are arbitrary finite types (a relabelling). A rule is a map `RuleMap` defined on every instance whose voter and candidate types lie in `Type`; `IsVotingRule` states nonemptiness and $|W|\le k$. $n>0$ and $m>0$ follow from $1\le k\le m$ and the support assumption.
-- source:
--   Baychkov, Lackner, Maly, Nardi, Peters, Beyond Lower Quota: Avoiding Overrepresentation in Multi-Winner Voting, arXiv:2606.19968v1, §2.1, printed p. 3, PDF p. 4

import Mathlib

/-!
# Approval-based multi-winner elections (Baychkov, Lackner, Maly, Nardi, Peters)

*Beyond Lower Quota: Avoiding Overrepresentation in Multi-Winner Voting*, arXiv:2606.19968v1,
§2.1, printed p. 3 (PDF p. 4): instances `(A, k)`, supporters `N(c)`, satisfaction `|A_i ∩ W|`,
the quota `q(N') = k|N'|/n`, voting rules, exhaustiveness and refinement.
-/

namespace BeyondLowerQuota

/-- An **instance** `(A, k)` of approval-based multi-winner voting (§2.1, printed p. 3, PDF p. 4):
a finite set of voters `V` (`N = [n]`, `n = |V|`), a finite set of candidates `C` (`m = |C|`),
an approval ballot `A i ⊆ C` for every voter, and a target committee size `k ∈ [m]`, i.e.
`1 ≤ k ≤ m`. Every candidate has at least one supporter (`n_c > 0`, the paper's technical
assumption); in particular `m > 0` and `n > 0`.

**Formalization Note** The paper takes `N = [n]` and `C = ⋃ᵢ Aᵢ`; here voters and candidates are
arbitrary finite types, which is a relabelling. -/
structure Election (V C : Type*) [Fintype V] [Fintype C] where
  /-- the approval ballot `A_i ⊆ C` of voter `i` -/
  A : V → Finset C
  /-- the target committee size `k` -/
  k : ℕ
  /-- `k ∈ [m]`: `1 ≤ k` -/
  one_le_k : 1 ≤ k
  /-- `k ∈ [m]`: `k ≤ m` -/
  k_le_card : k ≤ Fintype.card C
  /-- every candidate `c` has `n_c > 0` supporters -/
  supported : ∀ c : C, ∃ i : V, c ∈ A i

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

namespace Election

variable (E : Election V C)

/-- The supporters `N(c) = {i ∈ N : c ∈ A_i}` of a candidate (PDF p. 4); `n_c = |N(c)|`. -/
def supporters (c : C) : Finset V := Finset.univ.filter (fun i => c ∈ E.A i)

/-- The satisfaction `|A_i ∩ W|` of voter `i` with a set of candidates `W`. -/
def sat (W : Finset C) (i : V) : ℕ := (E.A i ∩ W).card

/-- The quota `q(N') = k|N'|/|N|` of a group of voters `N' ⊆ N` (PDF p. 4). It always uses the
target size `k`, never the size of the committee under discussion (footnote 8, PDF p. 8). -/
noncomputable def quota (N' : Finset V) : ℝ := (E.k : ℝ) * (N'.card : ℝ) / (Fintype.card V : ℝ)

/-- The quota `q_c = q(N(c))` of a candidate (PDF p. 4). -/
noncomputable def candQuota (c : C) : ℝ := E.quota (E.supporters c)

end Election

/-- A set-valued map from instances to sets of committees, defined on every instance (every finite
voter type and candidate type in `Type`). A **voting rule** (`IsVotingRule`) is such a map whose
value is a nonempty set of committees of size at most `k` (§2.1, PDF p. 4). -/
structure RuleMap where
  /-- the set `F(A, k)` of committees selected on the instance `E` -/
  apply : (V C : Type) → [Fintype V] → [DecidableEq V] → [Fintype C] → [DecidableEq C] →
    Election V C → Set (Finset C)

/-- `F` is a **voting rule**: it maps every instance `(A, k)` to a nonempty set of committees
`W ⊆ C` with `|W| ≤ k` (§2.1, PDF p. 4). -/
def IsVotingRule (F : RuleMap) : Prop :=
  ∀ (V C : Type) [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] (E : Election V C),
    (F.apply V C E).Nonempty ∧ ∀ W ∈ F.apply V C E, W.card ≤ E.k

/-- `F` is **exhaustive**: it only returns committees of size exactly `k`, `F(A, k) ⊆ P_k(C)`
(§2.1, PDF p. 4). -/
def IsExhaustive (F : RuleMap) : Prop :=
  ∀ (V C : Type) [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] (E : Election V C),
    ∀ W ∈ F.apply V C E, W.card = E.k

/-- `F` is a **refinement** of `G`: `F(A, k) ⊆ G(A, k)` for all inputs (§2.1, PDF p. 4). -/
def Refines (F G : RuleMap) : Prop :=
  ∀ (V C : Type) [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] (E : Election V C),
    F.apply V C E ⊆ G.apply V C E

end BeyondLowerQuota


