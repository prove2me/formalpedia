-- Prove2me | Definitions.hex_83.hex_35.Def_PosNegVotes_AsymmetricAxioms
-- name    : PosNegVotes_AsymmetricAxioms
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T17:32:01.967565+00:00
-- url     : https://prove2.me/theorems/8335c700-4730-5bbe-a18a-edf80fe0e55a
-- title:
--   Definition 4 ($\ell$-positive-cohesiveness), EJPR, PJPR and Definition 5 (Group Veto)
-- statement:
--   In the **asymmetric model** an outcome is a committee $W \subseteq C$, $|W| \le k$.
--   - **Definition 4.** For a positive integer $\ell \le k$, $S$ is **$\ell$-positively-cohesive** if there is a set $T$ of at least $\ell$ candidates with $T \subseteq A_S$ and $|S| - |D_c| \ge \ell \cdot n/k$ for every $c \in T$.
--   - $W$ provides **EJPR** if for every positive integer $\ell \le k$ and every $\ell$-positively-cohesive $S$ some $i \in S$ has $|A_i \cap W| \ge \ell$; it provides **PJPR** if $|(\bigcup_{i \in S} A_i) \cap W| \ge \ell$ for every such $\ell$ and $S$.
--   - **Definition 5.** $ap(T)$ is the set of voters approving some candidate of $T$. For a non-negative integer $\ell \le k$ and a set $T$ of at least $\ell$ candidates, $S$ is **$(\ell, T)$-negatively-cohesive** if $T \subseteq D_S$ and $|S| \ge |ap(T)| - \ell \cdot n/k$. $W$ provides **Group Veto** if $|W \cap T| \le \ell$ for every such $\ell$, $T$ and $(\ell, T)$-negatively-cohesive $S$.
-- source:
--   Kraiczy, Papasotiropoulos, Pierczyński, Skowron, Proportional Committee Elections with Positive and Negative Votes, arXiv:2503.01985v2, §4.1, Definitions 4, 5, PDF pp. 15–16

import Mathlib
import Definitions.hex_c6.hex_9f.Def_PosNegVotes_Election

namespace PosNegVotes

namespace Election

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
variable (E : Election V C)

/-- **Definition 4** (`ℓ`-positive-cohesiveness, PDF p. 15): for a positive integer `ℓ ⩽ k`, `S`
is `ℓ`-positively-cohesive if there is a set `T` of at least `ℓ` candidates with `T ⊆ A_S` and
`|S| − |D_c| ⩾ ℓ · n/k` for every `c ∈ T`. (`ℓ ≥ 1`, `ℓ ⩽ k` are imposed where it is used.) -/
def IsPositivelyCohesive (S : Finset V) (ℓ : ℕ) : Prop :=
  ∃ T : Finset C, ℓ ≤ T.card ∧ T ⊆ E.commonApproved S ∧
    ∀ c ∈ T, (ℓ : ℝ) * (Fintype.card V : ℝ) / (E.k : ℝ) ≤
      (S.card : ℝ) - ((E.disapprovers c).card : ℝ)

/-- **EJPR** (Extended Justified Positive Representation, PDF p. 15) of an outcome `W` (asymmetric
model, `W ⊆ C`): for every positive integer `ℓ ⩽ k` and every `ℓ`-positively-cohesive `S` there
is a voter `i ∈ S` with `|A_i ∩ W| ⩾ ℓ`. -/
def ProvidesEJPR (W : Finset C) : Prop :=
  ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ E.k → ∀ S : Finset V, E.IsPositivelyCohesive S ℓ →
    ∃ i ∈ S, ℓ ≤ (E.A i ∩ W).card

/-- **PJPR** (Proportional Justified Positive Representation, PDF p. 15): for every positive
integer `ℓ ⩽ k` and every `ℓ`-positively-cohesive `S`, `|(⋃_{i ∈ S} A_i) ∩ W| ⩾ ℓ`. -/
def ProvidesPJPR (W : Finset C) : Prop :=
  ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ E.k → ∀ S : Finset V, E.IsPositivelyCohesive S ℓ →
    ℓ ≤ ((S.biUnion E.A) ∩ W).card

/-- `ap(T)`, the voters approving at least one candidate of `T` (Definition 5, PDF p. 16). -/
def approversOfSet (T : Finset C) : Finset V :=
  Finset.univ.filter (fun i => ∃ c ∈ T, c ∈ E.A i)

/-- **Definition 5** (PDF p. 16): for a non-negative integer `ℓ ⩽ k` and a set `T` of at least `ℓ`
candidates, `S` is `(ℓ, T)`-negatively-cohesive if `T ⊆ D_S` and `|S| ⩾ |ap(T)| − ℓ · n/k`. -/
def IsNegativelyCohesive (ℓ : ℕ) (T : Finset C) (S : Finset V) : Prop :=
  T ⊆ E.commonDisapproved S ∧
    ((E.approversOfSet T).card : ℝ) - (ℓ : ℝ) * (Fintype.card V : ℝ) / (E.k : ℝ) ≤ (S.card : ℝ)

/-- **Group Veto** (Definition 5, PDF p. 16): for every non-negative integer `ℓ ⩽ k`, every set
`T` of at least `ℓ` candidates and every `(ℓ, T)`-negatively-cohesive group, `|W ∩ T| ⩽ ℓ`. -/
def ProvidesGroupVeto (W : Finset C) : Prop :=
  ∀ ℓ : ℕ, ℓ ≤ E.k → ∀ T : Finset C, ℓ ≤ T.card → ∀ S : Finset V,
    E.IsNegativelyCohesive ℓ T S → (W ∩ T).card ≤ ℓ

end Election

end PosNegVotes


