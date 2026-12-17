-- Prove2me | Definitions.hex_1b.hex_09.Def_FairCoreImputations_Basic
-- name    : FairCoreImputations_Basic
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:33:10.672065+00:00
-- url     : https://prove2.me/theorems/1b09e188-4ac6-57bf-b6aa-c2a811fce37e
-- title:
--   Assignment game: maximum weight matchings, essential/viable/subpar agents and teams, LP (2), H0 and its components, leximin/leximax/spread
-- statement:
--   The assignment game is the published `AssignmentGame.CoreLP` model: finite sets $U, V$ and a matrix $a \ge 0$; the graph $G=(U,V,E)$ has edge set $E=\{(i,j): a_{ij}>0\}$ and weights $w_{ij}=a_{ij}$. Agents are $U \sqcup V$; `profit p q` is $u_i$ or $v_j$.
--
--   1. **Maximum weight matching**: a set of pairwise disjoint pairs inside $E$ of weight $c(U\cup V)$ (`worth a univ univ`).
--   2. **Definitions 5 and 7**: an agent (team $e$) is *essential* if matched in (contained in) every maximum weight matching, *viable* if in some and not in another, *subpar* if in none.
--   3. **Definitions 6 and 8**: $q$ is *paid* in $p$ if $p_q>0$; $e=(u,v)$ is *fairly paid* if $p_u+p_v=w_e$ and *overpaid* if $p_u+p_v>w_e$.
--   4. **LP (2)**: the polytope $\{x\ge 0,\ x=0 \text{ off } E,\ \sum_j x_{ij}\le 1,\ \sum_i x_{ij}\le 1\}$ and incidence vectors of pair sets.
--   5. **$T_0$ and $H_0$** (p. 17): $T_0$ = essential and viable edges (those in some maximum weight matching); `compOf T x` is the vertex set of the component of $x$ in $(U\sqcup V, T)$; `h0Component a x` its $H_0$ version (isolated vertices are components).
--   6. **Definitions 15–17**: a component $C$ of $H_0$ is a *unique imputation component* if each of its vertices has the same profit in every core imputation, otherwise *fundamental*; $\mathrm{left}(C)=U(C)\cap U_e$, $\mathrm{right}(C)=V(C)\cap V_e$.
--   7. **Definition 11**: a *leximin core imputation* is a core imputation whose increasingly sorted list of essential profits is lexicographically largest over the core; a *leximax core imputation* one whose decreasingly sorted list is lexicographically **smallest** (the printed "largest" is a typo: the introduction, PDF 2, and Examples 1 and 3 fix "smallest").
--   8. **Definition 12**: $\mathrm{spread}(p)=p_{\max}-p_{\min}$ over essential agents; a *min-spread core imputation* minimizes it over the core.
--   9. **Theorem 3's order**: $(u,v)\le(u',v')$ iff $u_i\ge u'_i$ for all $i$; meet $(\max u,\min v)$, join $(\min u,\max v)$.
--   10. $M$ = the largest edge weight; $H(W)$ = the game induced on an agent set $W$ (Lemma 11) with projected payoffs.
--   11. **Lemma 4's oracle model**: a query $(A,B,F)$ is answered with the maximum weight of a matching of $G$ inside $A\cup B$ using edges of $F$; `vertexClass`, `edgeClass` give the class of Definitions 5, 7; $m=|E|$, $n=|U|+|V|$, $n_E$ = number of non-isolated vertices.
--
--   **Formalization Note** Real weights and payoffs (the paper's rationals are a special case). `spread` is $0$ when there is no essential agent (only in the edgeless game), via `sSup`/`sInf` of the empty set.
-- source:
--   Vazirani, Fair Core Imputations for the Assignment Game, arXiv:2402.11437v6, Section 3.1 and LP (2) (pp. 6-7), Definitions 5-8 (pp. 8-10), 11-12 (p. 12), 15-17 (p. 17), Theorem 3's order (p. 7), H(W_S) (p. 28), Lemma 4 (p. 17)

import Mathlib
import Definitions.hex_fb.hex_a6.Def_AssignmentGame_CoreLP_Game

namespace FairCoreImputations

/-!
# The assignment game: maximum weight matchings, classification, LP (2), H₀ and fairness notions

Vazirani, *Fair Core Imputations for the Assignment Game*, arXiv:2402.11437v6:
Section 3.1 (p. 6, PDF 7; LP (2) p. 7, PDF 8), Definitions 5–8 (pp. 8–10, PDF 9–11),
Definitions 11–12 (p. 12, PDF 13), Definitions 15–17 (p. 17, PDF 18), Lemma 11's H(W_S)
(p. 28, PDF 29), the order of Theorem 3 (p. 7, PDF 8) and the oracle model of Lemma 4
(p. 17 and Section 7.1, PDF 18, 20–21).

**Formalization Note.**
* The game is the published `AssignmentGame.CoreLP` model: finite types `U`, `V` and a matrix
  `a : U → V → ℝ` with `a ≥ 0` (a standing hypothesis of every theorem). The paper's graph
  `G = (U, V, E)` with positive weights `w : E → ℚ₊` is encoded as `a i j = w_{ij}` on `E` and
  `0` off `E`, so `E = edges a = {(i, j) | 0 < a i j}`; the encoding is a bijection between
  instances. Weights and payoffs are real (the paper's rationals are a special case).
* `AssignmentGame.CoreLP.worth a A B` is the paper's `c(A ∪ B)`: the largest weight of a set of
  disjoint pairs in `A × B`; pairs of weight `0` change no weight, so it is the maximum weight of
  a matching of `G` inside `A ∪ B`. `AssignmentGame.CoreLP.core a` is the paper's core: an
  imputation dividing `c(U ∪ V)` with every coalition receiving at least its worth; the
  singleton coalitions force the paper's nonnegativity `u, v ≥ 0`.
* A matching of `G` is a set of pairwise disjoint pairs inside `edges a`; a maximum weight
  matching is one of weight `worth a univ univ`.
* Agents are the vertices `U ⊕ V`; `profit p` reads a payoff pair `p = (u, v)` as a function on
  `U ⊕ V`.
* Leximin, leximax and spread (Definitions 11 and 12) are taken over the essential agents
  `U_e ∪ V_e` only, as printed. Definition 11 prints "lexicographically largest" for leximax;
  the introduction (PDF 2: "minimizing the largest share, then the second largest") and
  Examples 1 and 3 fix it as lexicographically **smallest** (typo repair).
* `spread` uses `sSup`/`sInf` of the finite set of essential profits; when there is no essential
  agent (only for the edgeless game) it is `0`.
-/

open Finset AssignmentGame.CoreLP

variable {U V : Type*} [Fintype U] [Fintype V]

/-- A payoff vector `(u, v)` of the assignment game. -/
abbrev Payoff (U V : Type*) := (U → ℝ) × (V → ℝ)

/-- The profit of an agent `q ∈ U ∪ V` under `p = (u, v)`: `u_i` for `q = i ∈ U`, `v_j` for
`q = j ∈ V`. -/
def profit (p : Payoff U V) : U ⊕ V → ℝ := Sum.elim p.1 p.2

/-- The edge set `E` of the graph `G`: the pairs of positive weight. -/
noncomputable def edges (a : U → V → ℝ) : Finset (U × V) :=
  open Classical in Finset.univ.filter (fun e => 0 < a e.1 e.2)

/-- The weight `∑_{(i,j) ∈ P} w_{ij}` of a set of pairs. -/
def weight (a : U → V → ℝ) (P : Finset (U × V)) : ℝ := ∑ e ∈ P, a e.1 e.2

/-- `P` is a maximum weight matching of `G`: a matching (pairwise disjoint pairs) inside `E`
whose weight is the worth `c(U ∪ V)` of the game. -/
def IsMaxWeightMatching (a : U → V → ℝ) (P : Finset (U × V)) : Prop :=
  IsMatching (Finset.univ : Finset U) (Finset.univ : Finset V) P ∧ P ⊆ edges a ∧
    weight a P = worth a Finset.univ Finset.univ

/-- The agent `q` is matched (covered) by the set of pairs `P`. -/
def IsMatchedIn (P : Finset (U × V)) (q : U ⊕ V) : Prop :=
  ∃ e ∈ P, q = Sum.inl e.1 ∨ q = Sum.inr e.2

/-- Definition 5(1): agent `q` is **essential**: matched in every maximum weight matching. -/
def IsEssential (a : U → V → ℝ) (q : U ⊕ V) : Prop :=
  ∀ P, IsMaxWeightMatching a P → IsMatchedIn P q

/-- Definition 5(2): agent `q` is **viable**: matched in some maximum weight matching and
unmatched in another. -/
def IsViable (a : U → V → ℝ) (q : U ⊕ V) : Prop :=
  (∃ P, IsMaxWeightMatching a P ∧ IsMatchedIn P q) ∧
    (∃ P, IsMaxWeightMatching a P ∧ ¬ IsMatchedIn P q)

/-- Definition 5(3): agent `q` is **subpar**: matched in no maximum weight matching. -/
def IsSubpar (a : U → V → ℝ) (q : U ⊕ V) : Prop :=
  ∀ P, IsMaxWeightMatching a P → ¬ IsMatchedIn P q

/-- Definition 7(1): team (edge) `e` is **essential**: in every maximum weight matching. -/
def IsEssentialEdge (a : U → V → ℝ) (e : U × V) : Prop :=
  ∀ P, IsMaxWeightMatching a P → e ∈ P

/-- Definition 7(2): team `e` is **viable**: in some maximum weight matching, not in another. -/
def IsViableEdge (a : U → V → ℝ) (e : U × V) : Prop :=
  (∃ P, IsMaxWeightMatching a P ∧ e ∈ P) ∧ (∃ P, IsMaxWeightMatching a P ∧ e ∉ P)

/-- Definition 7(3): team `e` is **subpar**: in no maximum weight matching. -/
def IsSubparEdge (a : U → V → ℝ) (e : U × V) : Prop :=
  ∀ P, IsMaxWeightMatching a P → e ∉ P

/-- Definition 6: agent `q` **gets paid** in `p` if its profit is positive. -/
def IsPaid (p : Payoff U V) (q : U ⊕ V) : Prop := 0 < profit p q

/-- Definition 8: team `e = (u, v)` is **fairly paid** in `p` if `p_u + p_v = w_e`. -/
def IsFairlyPaid (a : U → V → ℝ) (p : Payoff U V) (e : U × V) : Prop :=
  p.1 e.1 + p.2 e.2 = a e.1 e.2

/-- Definition 8: team `e = (u, v)` is **overpaid** in `p` if `p_u + p_v > w_e`. -/
def IsOverpaid (a : U → V → ℝ) (p : Payoff U V) (e : U × V) : Prop :=
  a e.1 e.2 < p.1 e.1 + p.2 e.2

/-- The polytope of LP (2) (p. 7, PDF 8), with one variable `x_{ij}` per edge (encoded as
`x i j = 0` off `E`): `x ≥ 0`, `∑_j x_{ij} ≤ 1` for every `i ∈ U`, `∑_i x_{ij} ≤ 1` for every
`j ∈ V`. -/
def matchingPolytope (a : U → V → ℝ) : Set (U → V → ℝ) :=
  {x | (∀ i j, 0 ≤ x i j) ∧ (∀ i j, (i, j) ∉ edges a → x i j = 0) ∧
    (∀ i, ∑ j, x i j ≤ 1) ∧ (∀ j, ∑ i, x i j ≤ 1)}

/-- The incidence vector of a set of pairs. -/
noncomputable def incidence (P : Finset (U × V)) : U → V → ℝ :=
  open Classical in fun i j => if (i, j) ∈ P then 1 else 0

/-- The (undirected, bipartite) graph on `U ⊕ V` with edge set `T`. -/
def graphOf (T : Finset (U × V)) : SimpleGraph (U ⊕ V) :=
  SimpleGraph.fromRel (fun x y => ∃ e ∈ T, x = Sum.inl e.1 ∧ y = Sum.inr e.2)

/-- The vertex set of the connected component of `x` in the graph `(U ⊕ V, T)` (isolated
vertices are components). -/
def compOf (T : Finset (U × V)) (x : U ⊕ V) : Set (U ⊕ V) :=
  {y | (graphOf T).Reachable x y}

/-- `T₀` (p. 17, PDF 18): the essential and viable edges, i.e. the edges lying in some maximum
weight matching. -/
noncomputable def tightCore (a : U → V → ℝ) : Finset (U × V) :=
  open Classical in (edges a).filter (fun e => ∃ P, IsMaxWeightMatching a P ∧ e ∈ P)

/-- The vertex set of the connected component of `x` in `H₀ = (U, V, T₀)`. -/
def h0Component (a : U → V → ℝ) (x : U ⊕ V) : Set (U ⊕ V) :=
  compOf (tightCore a) x

/-- Definition 15: a component `C` of `H₀` is a **unique imputation component** if the profit
of each of its vertices is the same in every core imputation of the game. -/
def IsUniqueImputationComponent (a : U → V → ℝ) (C : Set (U ⊕ V)) : Prop :=
  ∀ p ∈ core a, ∀ q ∈ core a, ∀ x ∈ C, profit p x = profit q x

/-- Definition 16: a component of `H₀` that is not a unique imputation component is
**fundamental**. -/
def IsFundamentalComponent (a : U → V → ℝ) (C : Set (U ⊕ V)) : Prop :=
  ¬ IsUniqueImputationComponent a C

/-- Definition 17: `left(C) = U(C) ∩ U_e`. -/
def leftPart (a : U → V → ℝ) (C : Set (U ⊕ V)) : Set U :=
  {i | Sum.inl i ∈ C ∧ IsEssential a (Sum.inl i)}

/-- Definition 17: `right(C) = V(C) ∩ V_e`. -/
def rightPart (a : U → V → ℝ) (C : Set (U ⊕ V)) : Set V :=
  {j | Sum.inr j ∈ C ∧ IsEssential a (Sum.inr j)}

/-- The profits of the essential agents `U_e ∪ V_e` under `p`, sorted in increasing order. -/
noncomputable def essentialProfitsAsc (a : U → V → ℝ) (p : Payoff U V) : List ℝ :=
  open Classical in
  ((Finset.univ.filter (fun q : U ⊕ V => IsEssential a q)).val.map (profit p)).sort (· ≤ ·)

/-- The profits of the essential agents under `p`, sorted in decreasing order. -/
noncomputable def essentialProfitsDesc (a : U → V → ℝ) (p : Payoff U V) : List ℝ :=
  (essentialProfitsAsc a p).reverse

/-- Definition 11 (leximin): `p` is a core imputation whose increasingly sorted list of essential
profits is lexicographically largest among all core imputations. -/
def IsLeximinCore (a : U → V → ℝ) (p : Payoff U V) : Prop :=
  p ∈ core a ∧ ∀ q ∈ core a, ¬ List.Lex (· < ·) (essentialProfitsAsc a p) (essentialProfitsAsc a q)

/-- Definition 11 (leximax, with the typo "largest" repaired to "smallest"): `p` is a core
imputation whose decreasingly sorted list of essential profits is lexicographically smallest
among all core imputations. -/
def IsLeximaxCore (a : U → V → ℝ) (p : Payoff U V) : Prop :=
  p ∈ core a ∧
    ∀ q ∈ core a, ¬ List.Lex (· < ·) (essentialProfitsDesc a q) (essentialProfitsDesc a p)

/-- Definition 12: `spread(p) = p_max − p_min` over the essential agents. -/
noncomputable def spread (a : U → V → ℝ) (p : Payoff U V) : ℝ :=
  sSup (profit p '' {q | IsEssential a q}) - sInf (profit p '' {q | IsEssential a q})

/-- Definition 12: a **min-spread core imputation** minimizes the spread over the core. -/
def IsMinSpreadCore (a : U → V → ℝ) (p : Payoff U V) : Prop :=
  p ∈ core a ∧ ∀ q ∈ core a, spread a p ≤ spread a q

/-- The partial order of Theorem 3 (p. 7, PDF 8): `(u, v) ≤ (u', v')` iff `u_i ≥ u'_i` for every
`i ∈ U`. -/
def coreLE (p q : Payoff U V) : Prop := ∀ i, q.1 i ≤ p.1 i

/-- The meet of Theorem 3: the bigger `u_i` and (forced by the core) the smaller `v_j`. -/
noncomputable def coreMeet (p q : Payoff U V) : Payoff U V :=
  (fun i => max (p.1 i) (q.1 i), fun j => min (p.2 j) (q.2 j))

/-- The join of Theorem 3: the smaller `u_i` and the bigger `v_j`. -/
noncomputable def coreJoin (p q : Payoff U V) : Payoff U V :=
  (fun i => min (p.1 i) (q.1 i), fun j => max (p.2 j) (q.2 j))

/-- The largest edge weight `M` of Theorem 8 (`0` for an empty `U × V`). -/
noncomputable def maxEdgeWeight (a : U → V → ℝ) : ℝ := ⨆ e : U × V, a e.1 e.2

/-! ### The induced subgame `H(W)` (Lemma 11, p. 28, PDF 29) -/

/-- The edge-weighted subgraph `H(W)` of `G` induced on a vertex set `W`, as an assignment game
on the agents of `W`. -/
def restrictGame (a : U → V → ℝ) (W : Set (U ⊕ V)) :
    {i : U // Sum.inl i ∈ W} → {j : V // Sum.inr j ∈ W} → ℝ :=
  fun i j => a i.1 j.1

/-- The projection of a payoff vector onto the agents of `W`. -/
def restrictPayoff (p : Payoff U V) (W : Set (U ⊕ V)) :
    Payoff {i : U // Sum.inl i ∈ W} {j : V // Sum.inr j ∈ W} :=
  (fun i => p.1 i.1, fun j => p.2 j.1)

/-- An agent of `H(W)` as an agent of `G`. -/
def liftAgent (W : Set (U ⊕ V)) :
    {i : U // Sum.inl i ∈ W} ⊕ {j : V // Sum.inr j ∈ W} → U ⊕ V :=
  Sum.map Subtype.val Subtype.val

/-! ### The oracle model of Lemma 4 -/

/-- A call to a weighted bipartite matching algorithm: the agents `A ⊆ U`, `B ⊆ V` and the
allowed edges `F` of a subgame of `G`. -/
structure MatchingQuery (U V : Type*) where
  A : Finset U
  B : Finset V
  F : Finset (U × V)

/-- The answer to a query: the weight of a maximum weight matching of the subgraph of `G` on
`A ∪ B` with edge set `F ∩ E`. -/
noncomputable def answer (a : U → V → ℝ) (q : MatchingQuery U V) : ℝ :=
  open Classical in worth (fun i j => if (i, j) ∈ q.F then a i j else 0) q.A q.B

/-- The three classes of Definitions 5 and 7. -/
inductive AgentClass
  | essential
  | viable
  | subpar
  deriving DecidableEq

/-- The class of an agent (Definition 5). -/
noncomputable def vertexClass (a : U → V → ℝ) (q : U ⊕ V) : AgentClass :=
  open Classical in
  if IsEssential a q then .essential else if IsViable a q then .viable else .subpar

/-- The class of a pair (Definition 7); a pair outside `E` lies in no matching of `G` and is
subpar. -/
noncomputable def edgeClass (a : U → V → ℝ) (e : U × V) : AgentClass :=
  open Classical in
  if IsEssentialEdge a e then .essential else if IsViableEdge a e then .viable else .subpar

/-- `m = |E|`. -/
noncomputable def numEdges (a : U → V → ℝ) : ℕ := (edges a).card

/-- `n = |U ∪ V|`. -/
def numVertices (U V : Type*) [Fintype U] [Fintype V] : ℕ := Fintype.card U + Fintype.card V

/-- The number of non-isolated vertices of `G`. -/
noncomputable def numCoveredVertices (a : U → V → ℝ) : ℕ :=
  open Classical in
  (Finset.univ.filter (fun q : U ⊕ V => ∃ e ∈ edges a, q = Sum.inl e.1 ∨ q = Sum.inr e.2)).card

end FairCoreImputations


