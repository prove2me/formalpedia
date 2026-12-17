-- Prove2me | Definitions.hex_65.hex_33.Def_MmsApsXos_Bipartite
-- name    : MmsApsXos_Bipartite
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:13:21.210075+00:00
-- url     : https://prove2.me/theorems/6533f878-04ab-5a1b-a590-55706a8c4cd1
-- title:
--   Bipartite matchings, case 4 of Lemma 2.1 and the big-item graph
-- statement:
--   For a bipartite graph $G(U,W,E)$ on finite sets: a **matching** is a set of edges without common endpoints; it is **maximal** if every edge of $G$ meets it; a **perfect matching between** $U'\subseteq U$ and $W'\subseteq W$ is a matching joining $U'$ to $W'$ that covers all of $U'$ and $W'$.
--
--   **Case 4 of Lemma 2.1** with parameter $\varepsilon$: partitions $(U_1,U_2,U_3)$ of $U$ and $(W_1,W_2,W_3)$ of $W$ with (a) $|U_1|=|W_1|$ and a perfect matching between $U_1$ and $W_1$; (b) no edges between $U_2$ and $W_3$ nor between $U_3$ and $W_2\cup W_3$; (c) $(1-60\varepsilon)|U|\le|W_2|<|U_2|$; (d) a perfect matching between every $U_2'\subseteq U_2$ with $|U_2'|=|W_2|$ and $W_2$.
--
--   **Big-item graph** (Section D, p. 52): $U=[n]$, $W=M$, an edge $(i,e)$ iff $v_i(\{e\})\ge\alpha$.
--
--   **Formalization Note** Partitions may have empty parts.
-- source:
--   Feige and Grinberg, On MMS, APS and XOS, arXiv:2605.08859v1, Lemma 2.1, p. 14; Section D, p. 52

import Mathlib

namespace MmsApsXos

/-!
# Bipartite graphs, matchings and the case-4 structure

Feige and Grinberg, *On MMS, APS and XOS*, arXiv:2605.08859v1: Lemma 2.1 (p. 14, restated as
Lemma D.1, p. 52) and its use on the big-item graph (Section D, p. 52).

**Formalization Note.**
* A bipartite graph `G(U, W, E)` is a relation `E : U → W → Prop` on finite types; `N(u)` is
  `{w | E u w}`.
* A matching is a finite set of edges no two of which share an endpoint. It is maximal when every
  edge of `G` shares an endpoint with it (no edge can be added). A matching covers `U` when every
  `u ∈ U` is an endpoint. A perfect matching between `U' ⊆ U` and `W' ⊆ W` is a matching whose
  edges join `U'` to `W'` and which covers every vertex of `U'` and of `W'`.
* `IsCase4 E ε U₁ U₂ U₃ W₁ W₂ W₃` is case 4 of Lemma 2.1: `(U₁,U₂,U₃)` and `(W₁,W₂,W₃)` are
  partitions (parts may be empty) with (a) `|U₁| = |W₁|` and a perfect matching between `U₁` and
  `W₁`, (b) no edges between `U₂` and `W₃` and between `U₃` and `W₂ ∪ W₃`,
  (c) `(1 − 60ε)|U| ≤ |W₂| < |U₂|`, (d) a perfect matching between every `U₂' ⊆ U₂` of size
  `|W₂|` and `W₂`.
-/

open Finset

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-- A matching of `G(U, W, E)`: edges of `G`, pairwise without a common endpoint. -/
def IsMatching (E : U → W → Prop) (Mt : Finset (U × W)) : Prop :=
  (∀ p ∈ Mt, E p.1 p.2) ∧ (∀ p ∈ Mt, ∀ q ∈ Mt, p.1 = q.1 → p = q) ∧
    (∀ p ∈ Mt, ∀ q ∈ Mt, p.2 = q.2 → p = q)

/-- A maximal matching (under inclusion): every edge of `G` meets an edge of the matching. -/
def IsMaximalMatching (E : U → W → Prop) (Mt : Finset (U × W)) : Prop :=
  IsMatching E Mt ∧ ∀ u w, E u w → (∃ p ∈ Mt, p.1 = u) ∨ (∃ p ∈ Mt, p.2 = w)

/-- A perfect matching between `U' ⊆ U` and `W' ⊆ W`. -/
def IsPerfectMatchingBetween (E : U → W → Prop) (U' : Finset U) (W' : Finset W)
    (Mt : Finset (U × W)) : Prop :=
  IsMatching E Mt ∧ (∀ p ∈ Mt, p.1 ∈ U' ∧ p.2 ∈ W') ∧ (∀ u ∈ U', ∃ p ∈ Mt, p.1 = u) ∧
    ∀ w ∈ W', ∃ p ∈ Mt, p.2 = w

/-- `(A₁, A₂)` partitions the finite type (parts may be empty). -/
def IsPartition2 {X : Type} [Fintype X] [DecidableEq X] (A₁ A₂ : Finset X) : Prop :=
  Disjoint A₁ A₂ ∧ A₁ ∪ A₂ = Finset.univ

/-- `(A₁, A₂, A₃)` partitions the finite type (parts may be empty). -/
def IsPartition3 {X : Type} [Fintype X] [DecidableEq X] (A₁ A₂ A₃ : Finset X) : Prop :=
  Disjoint A₁ A₂ ∧ Disjoint A₁ A₃ ∧ Disjoint A₂ A₃ ∧ A₁ ∪ A₂ ∪ A₃ = Finset.univ

/-- Case 4 of Lemma 2.1 (p. 14) for the parameter `ε`. -/
def IsCase4 (E : U → W → Prop) (ε : ℝ) (U₁ U₂ U₃ : Finset U) (W₁ W₂ W₃ : Finset W) : Prop :=
  IsPartition3 U₁ U₂ U₃ ∧ IsPartition3 W₁ W₂ W₃ ∧
    (U₁.card = W₁.card ∧ ∃ Mt, IsPerfectMatchingBetween E U₁ W₁ Mt) ∧
    ((∀ u ∈ U₂, ∀ w ∈ W₃, ¬ E u w) ∧ ∀ u ∈ U₃, ∀ w ∈ W₂ ∪ W₃, ¬ E u w) ∧
    ((1 - 60 * ε) * (Fintype.card U : ℝ) ≤ (W₂.card : ℝ) ∧ W₂.card < U₂.card) ∧
    ∀ U₂' ⊆ U₂, U₂'.card = W₂.card → ∃ Mt, IsPerfectMatchingBetween E U₂' W₂ Mt

/-- The big-item graph of Section D (p. 52): `U = [n]`, `W = M`, an edge `(i, e)` when item `e`
is big for agent `i`, `v_i(e) ≥ α`. -/
def bigItemGraph {n m : ℕ} (v : Fin n → Finset (Fin m) → ℝ) (α : ℝ) (i : Fin n) (e : Fin m) :
    Prop :=
  α ≤ v i {e}

end MmsApsXos


