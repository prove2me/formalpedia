-- Prove2me | Definitions.hex_18.hex_9c.Def_navigability
-- name    : navigability
-- status  : Definition
-- author  : @avi
-- created : 2026-12-02T19:30:01.458231+00:00
-- url     : https://prove2.me/theorems/189cf896-b53e-5f9f-af36-28558c92218b
-- title:
--   Navigable and $\gamma$-almost navigable graphs
-- statement:
--   Basic notions for graph-based nearest-neighbour search.
--
--   Let $P$ be a finite set of $n$ points and $d : P \times P \to \mathbb{R}$ a distance function with $d(p,p) = 0$ and $d(p,r) > 0$ for $p \neq r$ (no symmetry or triangle inequality is assumed). A directed graph $G = (P, E)$ is given by out-neighbourhoods $N(p) \subseteq P$.
--
--   1. **Navigable graph** (Definition 1). $G$ is navigable if for all $p \neq r$ there is an edge $(p, s) \in E$ with $d(s, r) < d(p, r)$.
--   2. **Progress set** (Definition 2). $C_p = \{ r \in P : \exists (p,s) \in E,\ d(s,r) < d(p,r) \}$.
--   3. **$\gamma$-almost navigable graph** (Definition 2). $G$ is $\gamma$-almost navigable if $$|C_p| \ge \gamma\,(n-1) \quad \text{for every } p \in P.$$
--   4. **Weak (non-strict) progress set** $C^{\le}_p = \{ r : \exists (p,s) \in E,\ d(s,r) \le d(p,r) \}$ and **weak $\gamma$-almost navigability** $|C^{\le}_p| \ge \gamma (n-1)$ for all $p$. This relaxation is meaningful for loop-free graphs.
--   5. **Ownership set** (Claim 1). For $S \subseteq P$ and $v \in S$, $U_{S,v}$ is the set of points $p$ for which $v$ is the *unique* closest element of $S$, i.e. $d(v,p) < d(x,p)$ for all $x \in S \setminus \{v\}$.
--   6. **Greedy search** for a query $q$: from the current node $x$, move to a closest out-neighbour $y$ of $x$ (with respect to $q$) provided $d(y,q) < d(x,q)$; stop when no out-neighbour is strictly closer. *Greedy search from $s$ can return $t$* means some such run (under some tie-breaking) starts at $s$ and stops at $t$.
--
--   These definitions underlie the results on navigable and almost navigable graphs: navigable graphs guarantee that greedy search answers every in-distribution query exactly, while $\gamma$-almost navigable graphs trade that guarantee for linear size.
--
--   **Formalization Note** Points form a finite type `V`, distances are real-valued with the node always the first argument of $d$, and graphs are maps `V → Finset V`. The edge count is $|E| = \sum_v |N(v)|$.
-- source:
--   Avi & Musco (2026), Almost Navigable Graphs, https://arxiv.org/abs/2607.14564, Section 1.1, Definitions 1 and 2

import Mathlib

/-!
# Graph navigability and γ-almost navigability

Base definitions from Avi–Musco, *Almost Navigable Graphs* (arXiv:2607.14564),
Definitions 1 and 2, together with greedy search on a directed graph.

Conventions
* The point set `P` is a finite type `V`; the distance is `d : V → V → ℝ`.
* A directed graph is given by its out-neighbourhoods `G : V → Finset V`.
* "Edge `(p, s)` makes progress towards `r`" means `d s r < d p r`
  (the graph node is always the *first* argument of `d`).
-/

namespace Navigability

variable {V : Type*}

/-- The distance assumptions of Definitions 1–2: `d(p,p) = 0` and `d(p,r) > 0` for `p ≠ r`.
(No symmetry or triangle inequality is assumed.) -/
structure IsDistance (d : V → V → ℝ) : Prop where
  self_eq_zero : ∀ p, d p p = 0
  pos_of_ne : ∀ p r, p ≠ r → 0 < d p r

/-- A directed graph on `V`, represented by out-neighbourhoods. -/
abbrev Graph (V : Type*) := V → Finset V

/-- Number of directed edges `|E| = ∑_v |N_out(v)|`. -/
def numEdges [Fintype V] (G : Graph V) : ℕ := ∑ v, (G v).card

/-- Definition 1. `G` is navigable if for all `p ≠ r` there is an edge `(p, s)` with
`d(s, r) < d(p, r)`. -/
def IsNavigable (d : V → V → ℝ) (G : Graph V) : Prop :=
  ∀ p r, p ≠ r → ∃ s ∈ G p, d s r < d p r

/-- The progress set `C_p = {r ∈ P | ∃ (p, s) ∈ E, d(s, r) < d(p, r)}` of Definition 2. -/
noncomputable def progressSet [Fintype V] (d : V → V → ℝ) (G : Graph V) (p : V) : Finset V := by
  classical
  exact Finset.univ.filter fun r => ∃ s ∈ G p, d s r < d p r

/-- Definition 2. `G` is `γ`-almost navigable if `|C_p| ≥ γ (n - 1)` for every `p`,
where `n = |P|`. -/
def IsAlmostNavigable [Fintype V] (d : V → V → ℝ) (G : Graph V) (γ : ℝ) : Prop :=
  ∀ p, γ * ((Fintype.card V : ℝ) - 1) ≤ ((progressSet d G p).card : ℝ)

/-- Weak (non-strict) progress set: `C^≤_p = {r ∈ P | ∃ (p, s) ∈ E, d(s, r) ≤ d(p, r)}`.
An out-edge only needs to bring `p` *no farther* from `r`. Meaningful for loop-free graphs:
a self-loop `(p, p)` would trivially put every `r` in `C^≤_p`. -/
noncomputable def weakProgressSet [Fintype V] (d : V → V → ℝ) (G : Graph V) (p : V) :
    Finset V := by
  classical
  exact Finset.univ.filter fun r => ∃ s ∈ G p, d s r ≤ d p r

/-- Weak `γ`-almost navigability: `|C^≤_p| ≥ γ (n - 1)` for every `p`. -/
def IsWeaklyAlmostNavigable [Fintype V] (d : V → V → ℝ) (G : Graph V) (γ : ℝ) : Prop :=
  ∀ p, γ * ((Fintype.card V : ℝ) - 1) ≤ ((weakProgressSet d G p).card : ℝ)

/-- The ownership set `U_{S,v}` of Claim 1: points `p` for which `v` is the *unique* closest
element of `S` (closeness measured as `d x p`, node first, matching the progress condition). -/
noncomputable def ownedBy [Fintype V] (d : V → V → ℝ) (S : Finset V) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun p => ∀ x ∈ S, x ≠ v → d v p < d x p

/-- One step of greedy search for query `q`: from `x`, move to an out-neighbour `y` that is a
closest out-neighbour to `q`, provided it is strictly closer to `q` than `x`. -/
def GreedyStep (d : V → V → ℝ) (G : Graph V) (q x y : V) : Prop :=
  y ∈ G x ∧ d y q < d x q ∧ ∀ z ∈ G x, d y q ≤ d z q

/-- Greedy search for `q` stops at `x` when no out-neighbour of `x` is strictly closer to `q`. -/
def GreedyStops (d : V → V → ℝ) (G : Graph V) (q x : V) : Prop :=
  ∀ y ∈ G x, d x q ≤ d y q

/-- Greedy search for `q` started at `s` can return `t` (under some tie-breaking rule). -/
def GreedyReturns (d : V → V → ℝ) (G : Graph V) (s q t : V) : Prop :=
  Relation.ReflTransGen (GreedyStep d G q) s t ∧ GreedyStops d G q t

end Navigability


