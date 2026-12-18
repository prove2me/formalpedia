-- Prove2me | Definitions.hex_49.hex_38.Def_BeyondLowerQuota_Apportionment
-- name    : BeyondLowerQuota_Apportionment
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:05:00.742057+00:00
-- url     : https://prove2.me/theorems/4938d528-dd76-53cb-9a90-e9716ec25233
-- title:
--   Apportionment instances, Definition 2 (upper, lower and near quota) and Definition 3 (divisor methods, Adams' method)
-- statement:
--   An instance is an **apportionment instance** if for all voters $i,j$ either $A_i=A_j$ or $A_i\cap A_j=\emptyset$, and $|A_i|=k$ for every voter. Voters with the same ballot form a **party**; the seats of party $P_\ell$ under $W$ are $a_\ell(W)=|A_i\cap W|$ for any $i\in P_\ell$.
--
--   **Definition 2.** An outcome $W$ satisfies apportionment **upper quota** (resp. **lower quota**) if $a_\ell\le\lceil q(P_\ell)\rceil$ (resp. $a_\ell\ge\lfloor q(P_\ell)\rfloor$) for every party, and **near quota** if there are no two parties $P_i,P_j$ with $|q(P_i)-(a_i-1)|<|q(P_i)-a_i|$ and $|q(P_j)-(a_j+1)|<|q(P_j)-a_j|$. A rule satisfies one of these if every outcome it selects on every apportionment instance does.
--
--   **Definition 3.** A divisor method is given by $d:\mathbb N\to\mathbb R_{\ge0}$ with $d(i)\le d(i+1)$. Starting from $W=\emptyset$ it repeatedly gives the next seat to a party maximizing $|P_\ell|/d(a_\ell)$, adding an arbitrary unchosen candidate of that party, until $|W|=k$; it returns every committee obtainable under some tie-breaking. By convention $i/0=\infty$ for $i>0$, and $i/0>j/0$ if $i>j$. **Adams' method** is $d_A=(0,1,2,\dots)$.
--
--   **Formalization Note** Parties are indexed by their members: `party i` is the set of voters with ballot $A_i$, and $a(W)$ for that party is `sat W i`. The divisor comparison $p'/d(a')\le p/d(a)$ is written $p'\,d(a)\le p\,d(a')$ when not both divisors vanish, and $p'\le p$ when both vanish, which is the paper's convention for positive party sizes.
-- source:
--   Baychkov, Lackner, Maly, Nardi, Peters, Beyond Lower Quota: Avoiding Overrepresentation in Multi-Winner Voting, arXiv:2606.19968v1, §2.2, Definitions 2 and 3, printed pp. 4–5, PDF pp. 5–6

import Mathlib
import Definitions.hex_ee.hex_32.Def_BeyondLowerQuota_Election

/-!
# Apportionment instances, quota axioms and divisor methods
(arXiv:2606.19968v1, §2.2, Definitions 2 and 3, printed pp. 4–5, PDF pp. 5–6)
-/

namespace BeyondLowerQuota

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

namespace Election

variable (E : Election V C)

/-- `(A, k)` is an **apportionment instance** (§2.2, printed p. 4, PDF p. 5): for all voters
`i, j` either `A_i = A_j` or `A_i ∩ A_j = ∅`, and `|A_i| = k` for every voter `i`. -/
def IsApportionment : Prop :=
  (∀ i j : V, E.A i = E.A j ∨ Disjoint (E.A i) (E.A j)) ∧ ∀ i : V, (E.A i).card = E.k

/-- The **party** of voter `i`: the class of voters with the same ballot (§2.2, PDF p. 5). In an
apportionment instance the parties `P_1, …, P_t` partition `N`, and the seats of the party of `i`
under `W` are `a(W) = |A_i ∩ W| = E.sat W i`. -/
def party (i : V) : Finset V := Finset.univ.filter (fun j => E.A j = E.A i)

/-- **Apportionment upper quota** for an outcome `W` (Definition 2, PDF p. 5): every party `P_ℓ`
has `a_ℓ ≤ ⌈q(P_ℓ)⌉`. Parties are indexed by their members `i`. -/
def AppUpperQuota (W : Finset C) : Prop :=
  ∀ i : V, (E.sat W i : ℤ) ≤ ⌈E.quota (E.party i)⌉

/-- **Apportionment lower quota** for an outcome `W` (Definition 2, PDF p. 5): every party `P_ℓ`
has `a_ℓ ≥ ⌊q(P_ℓ)⌋`. -/
def AppLowerQuota (W : Finset C) : Prop :=
  ∀ i : V, ⌊E.quota (E.party i)⌋ ≤ (E.sat W i : ℤ)

/-- **Apportionment near quota** for an outcome `W` (Definition 2, PDF p. 5): there do not exist
two parties `P_i`, `P_j` with `|q(P_i) − (a_i − 1)| < |q(P_i) − a_i|` and
`|q(P_j) − (a_j + 1)| < |q(P_j) − a_j|`. -/
def AppNearQuota (W : Finset C) : Prop :=
  ¬ ∃ i j : V,
    |E.quota (E.party i) - ((E.sat W i : ℝ) - 1)| < |E.quota (E.party i) - (E.sat W i : ℝ)| ∧
    |E.quota (E.party j) - ((E.sat W j : ℝ) + 1)| < |E.quota (E.party j) - (E.sat W j : ℝ)|

end Election

/-- A rule **satisfies apportionment upper quota** (Definition 2, PDF p. 5): on every apportionment
instance, every outcome `W` it selects and every party `P_ℓ` have `a_ℓ ≤ ⌈q(P_ℓ)⌉`. -/
def SatisfiesAppUpperQuota (F : RuleMap) : Prop :=
  ∀ (V C : Type) [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] (E : Election V C),
    E.IsApportionment → ∀ W ∈ F.apply V C E, E.AppUpperQuota W

/-- A rule **satisfies apportionment near quota** (Definition 2, PDF p. 5). -/
def SatisfiesAppNearQuota (F : RuleMap) : Prop :=
  ∀ (V C : Type) [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] (E : Election V C),
    E.IsApportionment → ∀ W ∈ F.apply V C E, E.AppNearQuota W

/-- **Definition 3** (printed p. 5, PDF p. 6): a divisor method is given by `d : ℕ → ℝ≥0` with
`d(i) ≤ d(i + 1)` for every `i ∈ ℕ`. -/
def IsDivisorFunction (d : ℕ → ℝ) : Prop := (∀ i, 0 ≤ d i) ∧ ∀ i, d i ≤ d (i + 1)

/-- The comparison `p'/d(a') ≤ p/d(a)` of divisor-method priorities, with the paper's convention
`i/0 = ∞` for `i ∈ ℕ_{>0}` and `i/0 > j/0` if `i > j` (Definition 3, PDF p. 6). Party sizes `p`,
`p'` are positive. -/
def divisorPriorityLE (d : ℕ → ℝ) (p a p' a' : ℕ) : Prop :=
  if d a = 0 ∧ d a' = 0 then p' ≤ p else (p' : ℝ) * d a ≤ (p : ℝ) * d a'

namespace Election

variable (E : Election V C)

/-- One step of the divisor method `d` (Definition 3, PDF p. 6): the seat goes to a party `P_ℓ`
(the party of voter `i`) maximizing `|P_ℓ|/d(a_ℓ)`, by adding an arbitrary unchosen candidate
approved by this party. -/
def DivisorStep (d : ℕ → ℝ) (W W' : Finset C) : Prop :=
  ∃ i : V, (∀ j : V, divisorPriorityLE d (E.party i).card (E.sat W i) (E.party j).card (E.sat W j)) ∧
    ∃ c ∈ E.A i, c ∉ W ∧ W' = insert c W

/-- The outcomes of the **divisor method** `d` (Definition 3, PDF p. 6): starting with `W = ∅`,
seats are allocated one at a time by `DivisorStep` until `|W| = k`; the method returns all
committees obtainable this way under some way of breaking ties. -/
def divisorMethod (d : ℕ → ℝ) : Set (Finset C) :=
  {W | ∃ Ws : ℕ → Finset C, Ws 0 = ∅ ∧ (∀ t < E.k, E.DivisorStep d (Ws t) (Ws (t + 1))) ∧
    W = Ws E.k}

end Election

/-- **Adams' method**: the divisor method `d_A = (0, 1, 2, …)` (§2.2, PDF p. 6). -/
def adamsDivisor (i : ℕ) : ℝ := i

end BeyondLowerQuota


