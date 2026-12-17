-- Prove2me | Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph
-- name    : IdentifyControl_Digraph
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:45:01.536621+00:00
-- url     : https://prove2.me/theorems/8eedf943-a65a-5080-bc9e-aac14cc65493
-- title:
--   Digraphs with parallel arcs, $s$-$t$-paths, cycles, unit $s$-$t$-flows $X^{\mathrm{flow}}_{G,s,t}$ and path vectors $X^{\mathrm{path}}_{G,s,t}$
-- statement:
--   A **digraph** $G=(V,E)$ has a type of arcs $E$ with tail and head maps to the nodes $V$, so parallel arcs, antiparallel arcs and loops are allowed.
--
--   - A **$u$-$w$-path** is a directed path $u=v_0\to\dots\to v_m=w$ with pairwise distinct nodes, identified with its arc set $P$ (for $u=w$ only the empty path).
--   - A **directed cycle** consists of arcs $a_0,\dots,a_m$ and distinct nodes $v_0,\dots,v_m$ with $a_i$ from $v_i$ to $v_{i+1}$ (indices mod $m+1$); a loop is a directed cycle. $G$ is a **DAG** if it has no directed cycle.
--   - An arc set $F$ **contains an undirected cycle** if there are distinct arcs $a_0,\dots,a_m\in F$ and distinct nodes $v_0,\dots,v_m$ with $a_i$ joining $v_i$ and $v_{i+1}$ (indices mod $m+1$) in either direction; loops and pairs of parallel or antiparallel arcs are undirected cycles.
--   - $X^{\mathrm{flow}}_{G,s,t}=\{x\in\mathbb R^E_{\ge0}: \sum_{e\in\delta^-(v)}x_e-\sum_{e\in\delta^+(v)}x_e=[v=t]-[v=s]\ \forall v\in V\}$, the unit $s$-$t$-flows.
--   - $X^{\mathrm{path}}_{G,s,t}=\{\chi_P: P\text{ an }s\text{-}t\text{-path}\}$, with $\chi_P$ the incidence vector of $P$.
--   - $E'=\{e: e\text{ lies on an }s\text{-}t\text{-path or on a directed cycle}\}$.
--   - For a family $\mathcal F$ of forbidden arc pairs, the **valid paths** $P_{\mathcal F}$ are the $s$-$t$-paths containing no pair $F\in\mathcal F$ entirely, and $X=\{\mathbf 1_P: P\in P_{\mathcal F}\}$.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control: On the Controllability of Combinatorial Optimization Problems, arXiv:2602.16311v1, §1, p. 1 (PDF 2); §4, p. 9 (PDF 10); Theorem 4.1, pp. 9–10 (PDF 10–11); Appendix C, p. 21 (PDF 22)

import Mathlib

set_option autoImplicit false

namespace IdentifyControl

open scoped BigOperators

/-- A **digraph** `G = (V, E)` (arXiv:2602.16311v1, §4, p. 9 (PDF 10)): arcs form a type `E` with a
tail and a head map to the node type `V`.

**Formalization Note** Arcs are a type, not a relation on `V`, so parallel arcs, antiparallel arcs
and loops are all allowed (the proof of Theorem 4.10 replaces an arc by a bundle of parallel
arcs). Finiteness of `V` and `E` is imposed by `Fintype` instances where it is needed. -/
structure Digraph (V E : Type) where
  /-- The tail (start node) of an arc. -/
  tail : E → V
  /-- The head (end node) of an arc. -/
  head : E → V

namespace Digraph

variable {V E : Type} (G : Digraph V E)

/-- `P ⊆ E` is (the arc set of) a **`u`-`w`-path** in `G`: a directed path
`u = v₀ → v₁ → ⋯ → v_m = w` along arcs `a₁, …, a_m` with pairwise distinct nodes (a simple path;
for `u = w` only the empty path).

**Formalization Note** A path is identified with its arc set, as in `χ_P` (arXiv:2602.16311v1,
§4, p. 9 (PDF 10)); since the nodes are distinct, the arcs are distinct and determined by the arc
set. -/
def IsPath [DecidableEq E] (u w : V) (P : Finset E) : Prop :=
  ∃ (m : ℕ) (v : Fin (m + 1) → V) (a : Fin m → E),
    Function.Injective v ∧ v 0 = u ∧ v (Fin.last m) = w ∧
    (∀ i : Fin m, G.tail (a i) = v i.castSucc ∧ G.head (a i) = v i.succ) ∧
    P = Finset.univ.image a

/-- `C ⊆ E` is (the arc set of) a **directed cycle**: arcs `a₀, …, a_m` and pairwise distinct
nodes `v₀, …, v_m` with `a_i` from `v_i` to `v_{i+1}` (indices mod `m + 1`); a loop is a directed
cycle of length one. -/
def IsDirectedCycle [DecidableEq E] (C : Finset E) : Prop :=
  ∃ (m : ℕ) (v : Fin (m + 1) → V) (a : Fin (m + 1) → E),
    Function.Injective v ∧
    (∀ i : Fin (m + 1), G.tail (a i) = v i ∧ G.head (a i) = v (i + 1)) ∧
    C = Finset.univ.image a

/-- `G` is a **directed acyclic graph** (DAG): it has no directed cycle (in particular no loop). -/
def IsDAG [DecidableEq E] : Prop :=
  ∀ C : Finset E, ¬ G.IsDirectedCycle C

/-- The arc set `F ⊆ E` **contains an undirected cycle**: a cycle of the underlying undirected
multigraph of `(V, F)` — pairwise distinct arcs `a₀, …, a_m ∈ F` and pairwise distinct nodes
`v₀, …, v_m` such that `a_i` joins `v_i` and `v_{i+1}` (indices mod `m + 1`) in either
orientation (arXiv:2602.16311v1, Theorem 4.1, p. 10 (PDF 11)).

**Formalization Note** A loop (`m = 0`) and two distinct parallel or antiparallel arcs (`m = 1`)
are undirected cycles, so `F` contains no undirected cycle iff `F` is a forest of the underlying
multigraph (independent in its graphic matroid). -/
def HasUndirectedCycle (F : Set E) : Prop :=
  ∃ (m : ℕ) (v : Fin (m + 1) → V) (a : Fin (m + 1) → E),
    Function.Injective v ∧ Function.Injective a ∧ (∀ i, a i ∈ F) ∧
    ∀ i : Fin (m + 1),
      (G.tail (a i) = v i ∧ G.head (a i) = v (i + 1)) ∨
        (G.tail (a i) = v (i + 1) ∧ G.head (a i) = v i)

/-- The **incidence vector** `χ_P ∈ {0,1}^E` of an arc set `P`. -/
noncomputable def indicator (P : Finset E) : E → ℝ :=
  fun e => open Classical in if e ∈ P then 1 else 0

/-- **Unit `s`-`t`-flows** `X^flow_{G,s,t}` (arXiv:2602.16311v1, §1, p. 1 (PDF 2) and §4, p. 9
(PDF 10)): `x ∈ ℝ^E_{≥0}` with flow conservation
`∑_{e ∈ δ⁻(v)} x_e − ∑_{e ∈ δ⁺(v)} x_e = b_v` for every node `v`, where `b = χ_t − χ_s`
(`b_s = −1`, `b_t = 1`, `b_v = 0` otherwise), `δ⁻(v)` the arcs entering and `δ⁺(v)` the arcs
leaving `v`.

**Formalization Note** A loop at `v` enters and leaves `v`, so it cancels in the balance of `v`.
For `s = t` the balance vector is `0` (the paper's formula `b_v = −1` if `v = s`, `1` if `v = t`
is read as `χ_t − χ_s`). -/
def Xflow [Fintype E] (s t : V) : Set (E → ℝ) :=
  {x | (∀ e, 0 ≤ x e) ∧ ∀ v : V,
    (open Classical in ∑ e ∈ Finset.univ.filter (fun e => G.head e = v), x e) -
      (open Classical in ∑ e ∈ Finset.univ.filter (fun e => G.tail e = v), x e) =
      (open Classical in (if v = t then (1 : ℝ) else 0) - (if v = s then 1 else 0))}

/-- **`s`-`t`-path incidence vectors** `X^path_{G,s,t} := {χ_P : P is an s-t-path in G}`
(arXiv:2602.16311v1, §4, p. 9 (PDF 10)). -/
def Xpath [DecidableEq E] (s t : V) : Set (E → ℝ) :=
  {x | ∃ P : Finset E, G.IsPath s t P ∧ x = indicator P}

/-- `E' := {e ∈ E : e is on an s-t-path or a directed cycle in G}` (arXiv:2602.16311v1,
Theorem 4.1, p. 9 (PDF 10)). -/
def arcsOnPathOrCycle [DecidableEq E] (s t : V) : Set E :=
  {e | (∃ P, G.IsPath s t P ∧ e ∈ P) ∨ (∃ C, G.IsDirectedCycle C ∧ e ∈ C)}

/-- **Valid paths** `P_F` for a family `F` of forbidden arc pairs (arXiv:2602.16311v1, Appendix C,
p. 21 (PDF 22)): the `s`-`t`-paths `P` with `F ∖ P ≠ ∅` for every `F ∈ 𝓕`, i.e. containing no
forbidden pair entirely. -/
def IsValidPath [DecidableEq E] (s t : V) (F : Set (Finset E)) (P : Finset E) : Prop :=
  G.IsPath s t P ∧ ∀ f ∈ F, ¬ f ⊆ P

/-- `X := {1_P : P ∈ P_F}` (arXiv:2602.16311v1, Theorem C.2, p. 22 (PDF 23)). -/
def XvalidPath [DecidableEq E] (s t : V) (F : Set (Finset E)) : Set (E → ℝ) :=
  {x | ∃ P : Finset E, G.IsValidPath s t F P ∧ x = indicator P}

end Digraph

end IdentifyControl


