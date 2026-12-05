-- Prove2me | Definitions.hex_e4.hex_9a.Def_khot_raman_core
-- name    : khot_raman_core
-- status  : Definition
-- author  : @LG
-- created : 2026-12-05T15:15:23.625171+00:00
-- url     : https://prove2.me/theorems/e49ad318-6321-5c17-b50a-c8f81aa3d622
-- title:
--   Hereditary graph properties and the parameterized problem P(G; k, Π): polymorphic properties, trivial/complete inclusion, size-based exclusions, and opaque complexity markers
-- statement:
--   # `khot_raman_core` — hereditary graph properties and the problem $P(G; k, \Pi)$
--
--   ## Source
--
--   Subhash Khot and Venkatesh Raman, *"Parameterized complexity of finding subgraphs with
--   hereditary properties"*, **Theoretical Computer Science** 289 (2002) 997–1008, §1–§3.
--
--   ## The paper's setting (verbatim)
--
--   §1: the problem $P(G; k, \Pi)$ — "deciding if a given graph $G$ has $k$ vertices that
--   induce a subgraph with property $\Pi$, where $\Pi$ is some hereditary property".
--
--   §2: "by a graph we mean an undirected graph with no loops or multiple edges"; "A graph
--   property Π is nontrivial if it holds for at least one graph and does not include all
--   graphs"; "A nontrivial graph property Π is hereditary if, whenever G has property Π, all
--   induced subgraphs of G also have property Π"; "we assume that Π is decidable; i.e. given
--   a graph G on n vertices, one can decide whether or not G has property Π in f(n) time for
--   some function f of n".
--
--   §1: "By a trivial graph, we mean a graph with no edges."
--
--   §3 (Lemma 1 proof): "let s and t, respectively, be the sizes of the smallest complete
--   graph and the smallest trivial graph which do not have property Π".
--
--   ## Formalization
--
--   All declarations are in namespace `KhotRaman2002` with an explicit universe `u`.
--
--   * The property $\Pi$ is modeled **polymorphically**: `P : ∀ {W : Type u}, SimpleGraph W →
--     Prop`.  This is forced by Mathlib's `SimpleGraph.induce : Set V → SimpleGraph ↥A` —
--     an induced subgraph changes the vertex type, so heredity must be able to move between
--     vertex types.
--   * `Hereditary P := ∀ {W} (G : SimpleGraph W) (A : Set W), P G → P (G.induce A)` — §2
--     heredity.
--   * `IncludesTrivial P := ∀ (W), P (⊥ : SimpleGraph W)` and `IncludesComplete P := ∀ (W),
--     P (⊤ : SimpleGraph W)` — a *trivial graph* is edgeless (§1: "a graph with no edges"),
--     modeled by the bottom graph `⊥`; a complete graph by the top graph `⊤`
--     (`SimpleGraph.top_adj : (⊤).Adj v w ↔ v ≠ w`).
--   * `ExcludesCompleteOfSize P s` (`0 < s` and no induced complete graph on exactly `s`
--     vertices has property `P`) and `ExcludesTrivialOfSize P t` — the size-explicit form of
--     "excludes some complete/trivial graph", with the minimality choice of the Lemma 1 proof
--     (§3, "the sizes of the smallest complete graph and the smallest trivial graph which do
--     not have property Π") folded in: graph properties in the paper's sense are
--     isomorphism-invariant, so excluding one complete graph of order $s$ excludes all.
--   * `Problem P G k := ∃ S : Finset V, S.card = k ∧ P (G.induce (↑S : Set V))` — the decision
--     problem $P(G; k, \Pi)$: $G$ has $k$ vertices inducing a subgraph with property $\Pi$.
--   * `Nontrivial P := ∃ W₁ W₂ G₁ G₂, P G₁ ∧ ¬ P G₂` — §2 nontriviality.
--   * Three documented **opaque markers** for the parameterized-complexity side conditions,
--     since Mathlib has no complexity-class hierarchy:
--     * `DecidableProp P` — §2: "we assume that Π is decidable …";
--     * `InFPT P` — the problem is fixed parameter tractable;
--     * `W1Complete P` — the problem is W[1]-complete (§2 membership via Lemma 3, hardness
--       via Lemma 4/Theorem 5).
--
--   ## Why the exclusions are size-based
--
--   The Lemma 1 argument only ever uses the excluded complete/trivial graphs through their
--   sizes $s, t$ (the Ramsey bound $\binom{s+t-2}{s-1}$ depends only on $s,t$).  Stating the
--   exclusions "of size $s$" / "of size $t$" makes every use of minimality explicit and keeps
--   the statements free of choice principles.
-- source:
--   Subhash Khot and Venkatesh Raman, "Parameterized complexity of finding subgraphs with hereditary properties," Theoretical Computer Science 289 (2002) 997-1008, §1-§3 (problem P(G;k,Π), heredity, trivial/complete graphs, Lemma 1 and its Ramsey bound R(p,q) ≤ (p+q-2 choose q-1) [10])

import Mathlib

set_option autoImplicit false

/-!
# Khot–Raman 2002 — core definitions: hereditary graph properties and P(G; k, Π)

Framework of Subhash Khot and Venkatesh Raman, "Parameterized complexity of
finding subgraphs with hereditary properties", Theoretical Computer Science
289 (2002) 997–1008.

The paper studies the parameterized problem `P(G; k, Π)`: given a graph `G`, an
integer parameter `k` and a fixed nontrivial hereditary property `Π`, decide
whether `G` has `k` vertices inducing a subgraph with property `Π`.  Section 5
states the dichotomy: "...if the property includes all trivial graphs and all
complete graphs or if it excludes some trivial graph as well as some complete
graph, then the problem is fixed parameter tractable and is W[1]-complete
otherwise."

Modeling conventions (documented in the mission description):

* Graphs are `SimpleGraph W` for a vertex type `W`; the paper's graphs are
  finite, undirected and loopless (§2: "by a graph we mean an undirected graph
  with no loops or multiple edges").  Induced subgraphs `G[A]` are modeled by
  `G.induce (↑A : Set W) : SimpleGraph ↥A` (Mathlib's `SimpleGraph.induce`;
  the vertices become the subtype `↥A`).  Consequently the property `Π` is
  modeled by a *polymorphic* predicate `P : ∀ {W : Type u}, SimpleGraph W → Prop`,
  because `G.induce A` changes the vertex type.  A "trivial graph" is an
  edgeless graph (§1: "By a trivial graph, we mean a graph with no edges"),
  modeled by `(⊥ : SimpleGraph W)`; a complete graph by `(⊤ : SimpleGraph W)`.
* `Hereditary P` formalizes §2: "A nontrivial graph property Π is hereditary
  if, whenever G has property Π, all induced subgraphs of G also have
  property Π."
* `IncludesTrivial P` / `IncludesComplete P` formalize "Π includes all trivial
  graphs / all complete graphs".  The size-based exclusion hypotheses
  `ExcludesCompleteOfSize P s` / `ExcludesTrivialOfSize P t` formalize "Π
  excludes some complete graph of order s / some trivial graph of order t",
  with the minimality choice of the Lemma 1 proof folded in (§3: "let s and t,
  respectively, be the sizes of the smallest complete graph and the smallest
  trivial graph which do not have property Π").
* `Problem P G k` is the paper's decision problem `P(G; k, Π)`.
* Parameterized-complexity side conditions are opaque markers:
  `DecidableProp P` ("Π is decidable", §2: "we assume that Π is decidable; i.e.
  given a graph G on n vertices, one can decide whether or not G has property Π
  in f(n) time for some function f of n"), `InFPT P` ("the problem P(G; k, Π)
  is fixed parameter tractable") and `W1Complete P` ("the problem P(G; k, Π) is
  W[1]-complete").  Mathlib has no parameterized-complexity hierarchy; the
  class-level statements of the paper (Lemma 3, Lemma 4, Theorems 5–6,
  Corollaries 7–9) are recorded with these documented markers.
-/

namespace KhotRaman2002

universe u

/-- A graph property `P` is **hereditary** if it passes to induced subgraphs
(the paper, §2: "A nontrivial graph property Π is hereditary if, whenever G has
property Π, all induced subgraphs of G also have property Π").  Since
`G.induce A` has vertex type `↥A`, the property is polymorphic in the vertex
type. -/
def Hereditary (P : ∀ {W : Type u}, SimpleGraph W → Prop) : Prop :=
  ∀ {W : Type u} (G : SimpleGraph W) (A : Set W), P G → P (G.induce A)

/-- The property `P` **includes all trivial graphs**: every edgeless graph (the
paper, §1: "By a trivial graph, we mean a graph with no edges") of every order
satisfies `P`. -/
def IncludesTrivial (P : ∀ {W : Type u}, SimpleGraph W → Prop) : Prop :=
  ∀ (W : Type u), P (⊥ : SimpleGraph W)

/-- The property `P` **includes all complete graphs**: every complete graph of
every order satisfies `P`. -/
def IncludesComplete (P : ∀ {W : Type u}, SimpleGraph W → Prop) : Prop :=
  ∀ (W : Type u), P (⊤ : SimpleGraph W)

/-- `P` **excludes some complete graph of order `s`** (with `s ≥ 1`): no induced
complete graph on exactly `s` vertices satisfies `P`.  This is the size-explicit
form of the paper's "excludes some complete graph", with the minimality choice
of the Lemma 1 proof folded in (§3: "let s and t, respectively, be the sizes of
the smallest complete graph and the smallest trivial graph which do not have
property Π"; graph properties are isomorphism-invariant in the paper's sense,
so excluding one complete graph of order `s` excludes every one). -/
def ExcludesCompleteOfSize (P : ∀ {W : Type u}, SimpleGraph W → Prop) (s : ℕ) : Prop :=
  0 < s ∧ ∀ {W : Type u} (S : Finset W), S.card = s →
    ¬ P ((⊤ : SimpleGraph W).induce (↑S : Set W))

/-- `P` **excludes some trivial graph of order `t`** (with `t ≥ 1`): no induced
edgeless graph on exactly `t` vertices satisfies `P`. -/
def ExcludesTrivialOfSize (P : ∀ {W : Type u}, SimpleGraph W → Prop) (t : ℕ) : Prop :=
  0 < t ∧ ∀ {W : Type u} (S : Finset W), S.card = t →
    ¬ P ((⊥ : SimpleGraph W).induce (↑S : Set W))

/-- The paper's decision problem `P(G; k, Π)` (§1): does `G` have `k` vertices
that induce a subgraph with property `Π`? -/
def Problem (P : ∀ {W : Type u}, SimpleGraph W → Prop) {V : Type u} (G : SimpleGraph V)
    (k : ℕ) : Prop :=
  ∃ S : Finset V, S.card = k ∧ P (G.induce (↑S : Set V))

/-- The property `P` is **nontrivial** (§2: "A graph property Π is nontrivial if
it holds for at least one graph and does not include all graphs"). -/
def Nontrivial (P : ∀ {W : Type u}, SimpleGraph W → Prop) : Prop :=
  ∃ (W₁ W₂ : Type u) (G₁ : SimpleGraph W₁) (G₂ : SimpleGraph W₂), P G₁ ∧ ¬ P G₂

/-- Opaque marker: the property `P` is **decidable** (§2: "we assume that Π is
decidable; i.e. given a graph G on n vertices, one can decide whether or not G
has property Π in f(n) time for some function f of n").  Mathlib has no
complexity-theoretic decidability layer for graph properties. -/
opaque DecidableProp (P : ∀ {W : Type u}, SimpleGraph W → Prop) : Prop

/-- Opaque marker: the problem `P(G; k, Π)` is **fixed parameter tractable**
(§1: solvable in time `f(k) · n^O(1)` for a function `f` depending only on the
parameter `k`).  Mathlib has no parameterized-complexity class hierarchy. -/
opaque InFPT (P : ∀ {W : Type u}, SimpleGraph W → Prop) : Prop

/-- Opaque marker: the problem `P(G; k, Π)` is **W[1]-complete** (§2: membership
in `W[1]` via parametric reductions to weft-bounded circuit families; the paper
reduces to the weight-`k` circuit problem and the `k`-step Turing machine
halting problem).  Mathlib has no parameterized-complexity class hierarchy. -/
opaque W1Complete (P : ∀ {W : Type u}, SimpleGraph W → Prop) : Prop

end KhotRaman2002


