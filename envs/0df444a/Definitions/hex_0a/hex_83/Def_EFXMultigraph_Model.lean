-- Prove2me | Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
-- name    : EFXMultigraph_Model
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T20:47:52.137513+00:00
-- url     : https://prove2.me/theorems/0a83c680-668d-5bd1-abff-13082d3213b5
-- title:
--   Section 2 — fair-division and multigraph instances, cancelable valuations, allocations, orientations, EFX, and the value-oracle cost model
-- statement:
--   An instance $\langle N,M,\{v_i\}\rangle$ has agents $N=[n]$, goods $M=[m]$ and valuations $v_i:2^M\to\mathbb R_{\ge0}$ that are monotone ($S\subseteq T\Rightarrow v(S)\le v(T)$). A valuation $v$ is **cancelable** if for all bundles $S,T$ and every good $g\notin S\cup T$, $v(S\cup g)>v(T\cup g)$ implies $v(S)>v(T)$. A **multigraph instance** is given by a finite multigraph $G=(V,E)$ whose vertices are the agents and whose edges are the goods (parallel edges allowed, no loops); $E_i$ is the set of goods incident to $i$, $E_{i,j}=E_{j,i}$ the goods joining $i$ and $j$, $E_{i,A}=\bigcup_{j\in A}E_{i,j}$, and $v_i(S)=v_i(S\cap E_i)$ for all $S$.
--
--   A (partial) **allocation** $X=\langle X_1,\dots,X_n\rangle$ has pairwise disjoint bundles; it is **complete** if $\bigcup_iX_i=M$, and an **orientation** if moreover $X_i\subseteq E_i$. Agent $i$ **envies** $j$ if $v_i(X_j)>v_i(X_i)$ and **strongly envies** $j$ if $v_i(X_j\setminus g)>v_i(X_i)$ for some $g\in X_j$. $X$ is **EFX** if no agent strongly envies another. In a two-bundle partition $(A,B)$ both bundles are **EFX-feasible** for an agent if, holding either one, she does not strongly envy the other.
--
--   **Cost model.** A value-oracle program is a finite tree of queries $v_i(S)$; which query is asked next, and the output, may depend on the discrete input and on earlier answers. Its cost is the number of queries on the path followed. "Polynomial time" in this mission means: one program family, fixed before the instance, with a number of queries bounded by a fixed polynomial in $n+m$.
--
--   **Formalization Note.** Agents are `Fin n`, goods `Fin m` (0-indexed). `ends g : Sym2 (Fin n)` gives the endpoints of the edge $g$; `loopless` excludes loops, so $E_{i,i}=\emptyset$. `FairDivisionInstance` is the general object; `MultigraphInstance` extends it with the multigraph and the support condition. An allocation is a function `Fin n → Finset (Fin m)` and disjointness is the separate predicate `IsAllocation`, which is part of `IsOrientation` and `IsCompleteEFX`. The source fixes no bit encoding of real-valued cancelable valuations and treats comparisons as elementary; `OracleProg` makes the cost model explicit (bookkeeping between queries is not counted).
-- source:
--   arXiv:2606.18665v1, Section 2, pp. 6–7 (PDF 6–7); cost model for Theorem 3.4, pp. 7, 11, 34

import Mathlib

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-! # Fair division on multigraphs with cancelable valuations

Afshinmehr, Ashuri, Mahmoudkhan, Mehlhorn, Shahrezaei, *EFX Allocations Exist on Multi-Graphs*,
arXiv:2606.18665v1, Section 2, pp. 6–7.

Agents are `Fin n` (the paper's `[n]`), goods are `Fin m` (the paper's `[m]`), both 0-indexed.
A valuation is a set function `Finset G → ℝ`; a bundle is a `Finset` of goods. -/

section Valuations

variable {G : Type*} [DecidableEq G]

/-- p. 7: `v` is monotone: `S ⊆ T ⊆ M` implies `v(S) ≤ v(T)`. -/
def IsMonotoneValuation (v : Finset G → ℝ) : Prop :=
  ∀ S T : Finset G, S ⊆ T → v S ≤ v T

/-- p. 6: valuations take values in `ℝ_{≥ 0}`. -/
def IsNonnegValuation (v : Finset G → ℝ) : Prop :=
  ∀ S : Finset G, 0 ≤ v S

/-- p. 7 (Berger et al.): `v` is cancelable if for any two bundles `S, T` and any good
`g ∉ S ∪ T`, `v(S ∪ g) > v(T ∪ g)` implies `v(S) > v(T)`. (No disjointness of `S` and `T` is
required, as on the page.) -/
def IsCancelable (v : Finset G → ℝ) : Prop :=
  ∀ (S T : Finset G) (g : G), g ∉ S ∪ T → v (insert g T) < v (insert g S) → v T < v S

/-- p. 7: an agent with valuation `v` strongly envies bundle `T` with respect to bundle `S` if
`v(T \ g) > v(S)` for some good `g ∈ T`. -/
def StronglyEnviesBundle (v : Finset G → ℝ) (S T : Finset G) : Prop :=
  ∃ g ∈ T, v S < v (T.erase g)

/-- p. 7: in the two-bundle partition `(A, B)`, both bundles are EFX-feasible for an agent with
valuation `v`: holding either bundle, she does not strongly envy the other one. (Not strongly
envying one's own bundle is automatic for a monotone valuation.) -/
def EFXFeasiblePair (v : Finset G → ℝ) (A B : Finset G) : Prop :=
  ¬ StronglyEnviesBundle v A B ∧ ¬ StronglyEnviesBundle v B A

end Valuations

/-- Section 2, p. 6: an instance `⟨N, M, {v_i}⟩` of discrete fair division with `N = [n]` and
`M = [m]`; every `v_i : 2^M → ℝ_{≥0}` is monotone (p. 7). -/
structure FairDivisionInstance (n m : ℕ) where
  /-- the valuation profile `v_i(S)` -/
  v : Fin n → Finset (Fin m) → ℝ
  nonneg : ∀ i, IsNonnegValuation (v i)
  mono : ∀ i, IsMonotoneValuation (v i)

/-- p. 7: a finite multigraph `G = (V, E)` whose vertices are the `n` agents and whose edges are
the `m` goods. `ends g` is the unordered pair of endpoints of the edge `g`. Parallel edges are
allowed (several goods may have the same endpoints); loops are not, since every good joins two
agents. -/
structure Multigraph (n m : ℕ) where
  ends : Fin m → Sym2 (Fin n)
  loopless : ∀ g, ¬ (ends g).IsDiag

namespace Multigraph

variable {n m : ℕ}

/-- p. 7: `E_i`, the goods (edges) incident to agent `i`. -/
def E (Γ : Multigraph n m) (i : Fin n) : Finset (Fin m) :=
  Finset.univ.filter fun g => i ∈ Γ.ends g

/-- p. 7: `E_{i,j} = E_{j,i}`, the goods (parallel edges) joining agents `i` and `j`. It is empty
for `i = j` (no loops). -/
def Eij (Γ : Multigraph n m) (i j : Fin n) : Finset (Fin m) :=
  Finset.univ.filter fun g => Γ.ends g = s(i, j)

/-- p. 7: `E_{i,A} = ⋃_{j ∈ A} E_{i,j}`, the goods between agent `i` and the set `A` of agents. -/
def EiA (Γ : Multigraph n m) (i : Fin n) (A : Finset (Fin n)) : Finset (Fin m) :=
  A.biUnion fun j => Γ.Eij i j

end Multigraph

/-- p. 7: a fair-division instance defined on the multigraph `graph`: the value of a set of goods
to agent `i` depends only on the goods incident to `i`, `v_i(S) = v_i(S ∩ E_i)`. -/
structure MultigraphInstance (n m : ℕ) extends FairDivisionInstance n m where
  graph : Multigraph n m
  supported : ∀ (i : Fin n) (S : Finset (Fin m)), v i S = v i (S ∩ graph.E i)

/-- p. 7: every agent of the instance has a cancelable valuation. -/
def MultigraphInstance.Cancelable {n m : ℕ} (I : MultigraphInstance n m) : Prop :=
  ∀ i, IsCancelable (I.v i)

/-! ## Allocations, orientations, envy and EFX (p. 7) -/

section Allocations

variable {n m : ℕ}

/-- An ordered collection of bundles `X = ⟨X_1, …, X_n⟩` (not necessarily disjoint). -/
abbrev Alloc (n m : ℕ) := Fin n → Finset (Fin m)

/-- p. 7: a (partial) allocation: the bundles are pairwise disjoint. -/
def IsAllocation (X : Alloc n m) : Prop :=
  Pairwise fun i j => Disjoint (X i) (X j)

/-- The goods allocated in `X`, `⋃_i X_i`. -/
def allocated (X : Alloc n m) : Finset (Fin m) :=
  Finset.univ.biUnion X

/-- p. 7: `X` is complete if every good is allocated, `⋃_i X_i = [m]`. -/
def IsComplete (X : Alloc n m) : Prop :=
  allocated X = Finset.univ

/-- p. 7: a (partial) orientation: a partial allocation in which every agent only receives goods
incident to her, `X_i ⊆ E_i`. -/
def IsOrientation (Γ : Multigraph n m) (X : Alloc n m) : Prop :=
  IsAllocation X ∧ ∀ i, X i ⊆ Γ.E i

/-- p. 7: agent `i` envies agent `j` in `X`: `v_i(X_j) > v_i(X_i)`. -/
def Envies (v : Fin n → Finset (Fin m) → ℝ) (X : Alloc n m) (i j : Fin n) : Prop :=
  v i (X i) < v i (X j)

/-- p. 7: agent `i` strongly envies agent `j` in `X`: `v_i(X_j \ g) > v_i(X_i)` for some
`g ∈ X_j`. -/
def StronglyEnvies (v : Fin n → Finset (Fin m) → ℝ) (X : Alloc n m) (i j : Fin n) : Prop :=
  StronglyEnviesBundle (v i) (X i) (X j)

/-- p. 7: `X` is EFX if no agent strongly envies any other agent. -/
def IsEFX (v : Fin n → Finset (Fin m) → ℝ) (X : Alloc n m) : Prop :=
  ∀ i j, i ≠ j → ¬ StronglyEnvies v X i j

/-- A complete EFX allocation: pairwise-disjoint bundles covering every good, with no strong
envy. (No orientation requirement.) -/
def IsCompleteEFX (v : Fin n → Finset (Fin m) → ℝ) (X : Alloc n m) : Prop :=
  IsAllocation X ∧ IsComplete X ∧ IsEFX v X

end Allocations

/-! ## The computational model for "computable in polynomial time"

The paper does not fix a bit encoding of real-valued cancelable valuations; it treats valuation
comparisons as elementary operations (pp. 7, 11, 34). We make the cost model explicit: an
algorithm is a *value-oracle program*, a finite tree of queries `v_i(S)` whose shape may depend on
the discrete input (the multigraph, unit bundles, an allocation) and on the answers of earlier
queries, but not otherwise on the valuations. Its cost is the number of oracle queries on the
path followed. "Polynomial time" means: one program family, fixed before the instance, whose
number of queries is bounded by a fixed polynomial in `n + m`. Bookkeeping between queries
(set operations on the discrete data) is not counted. -/

/-- A value-oracle program over `n` agents and `m` goods returning a value of type `α`:
either it returns, or it asks the oracle for `v_i(S)` and continues with the answer. -/
inductive OracleProg (n m : ℕ) (α : Type) : Type where
  | ret : α → OracleProg n m α
  | query : Fin n → Finset (Fin m) → (ℝ → OracleProg n m α) → OracleProg n m α

namespace OracleProg

variable {n m : ℕ} {α : Type}

/-- The output of the program when the oracle answers with the valuations `v`. -/
def eval (v : Fin n → Finset (Fin m) → ℝ) : OracleProg n m α → α
  | ret a => a
  | query i S k => eval v (k (v i S))

/-- The number of oracle queries the program makes when the oracle answers with `v`. -/
def queries (v : Fin n → Finset (Fin m) → ℝ) : OracleProg n m α → ℕ
  | ret _ => 0
  | query i S k => queries v (k (v i S)) + 1

end OracleProg

end EFXMultigraph


