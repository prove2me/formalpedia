-- Prove2me | Definitions.hex_ea.hex_55.Def_RandAKR_Bipartite
-- name    : RandAKR_Bipartite
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T08:18:25.184044+00:00
-- url     : https://prove2.me/theorems/ea552f24-db1a-5c68-8f08-3f41509e520c
-- title:
--   Bipartite graph properties and symmetric restrictions
-- statement:
--   A bipartite graph with row set $U$ and column set $V$ is identified with its set of cells in $U\times V$. A *bipartite graph property* is a function $g:2^{U\times V}\to\{0,1\}$ invariant under independent permutations of the rows and of the columns.
--
--   1. A *symmetric restriction* leaves free the cells of a rectangle $A\times B$, with the free rows interchangeable and the free columns interchangeable.
--   2. A *line* is a row or a column. For a set $X$ of lines and a graph $P$, $N_P[X]$ consists of $X$ together with all lines that share a cell of $P$ with a line of $X$; its rows and its columns are given separately.
--   3. For $p$ rows and $q$ columns, the block height and the standard block width are
--   $$a=\left\lceil\frac p{\sqrt q}\right\rceil,\qquad b=\lceil\sqrt q\rceil .$$
--   4. The standing assumption of Section 6 is that $p\le q$ and that $g$ is nontrivial and increasing with $R_{1/3}(g)\le\delta\,p\sqrt q$.
--
--   All lemmas about bipartite properties in this mission are stated in this vocabulary.
--
--   **Formalization Note** The query complexity is that of $g$ as a Boolean function on the cells. The paper's $o(p\sqrt q)$ is replaced by an explicit constant $\delta$.
-- source:
--   X. Sun, C. Wang, An Omega(n^(3/2)) Randomized Query Lower Bound for Monotone Graph Properties, arXiv:2612.06110v2, https://arxiv.org/abs/2612.06110v2, p. 3, Section 2 (matrix notation, symmetric restrictions); p. 8, Section 6 (a, b, regime, line sets, N_P[X])

import Mathlib
import Definitions.hex_67.hex_22.Def_RandAKR_Query
import Definitions.hex_69.hex_c8.Def_RandAKR_Restriction

/-!
# Bipartite graph properties and symmetric restrictions

Source: X. Sun, C. Wang, arXiv:2612.06110v2, Sections 2 and 6.
A bipartite graph with row set `U` and column set `V` is the set `X : Set (U × V)` of its cells.
-/

namespace RandAKR

variable {U V : Type}

/-- `g` is a bipartite graph property: it is invariant under independent permutations of the rows
and of the columns. -/
def IsBipartiteProperty (g : Set (U × V) → Bool) : Prop :=
  ∀ (σ : Equiv.Perm U) (τ : Equiv.Perm V) (X : Set (U × V)), g (Prod.map σ τ '' X) = g X

/-- The rows in `S` are interchangeable in the restriction `ρ`. -/
def RowsInterchangeable (g : Set (U × V) → Bool) (ρ : Restriction (Set (U × V))) (S : Finset U) :
    Prop :=
  ∀ σ : Equiv.Perm U, (∀ u, u ∉ S → σ u = u) →
    Prod.map σ id '' ρ.free = ρ.free ∧
      ∀ X ⊆ ρ.free, g (ρ.fixed ∪ Prod.map σ id '' X) = g (ρ.fixed ∪ X)

/-- The columns in `S` are interchangeable in the restriction `ρ`. -/
def ColsInterchangeable (g : Set (U × V) → Bool) (ρ : Restriction (Set (U × V))) (S : Finset V) :
    Prop :=
  ∀ τ : Equiv.Perm V, (∀ v, v ∉ S → τ v = v) →
    Prod.map id τ '' ρ.free = ρ.free ∧
      ∀ X ⊆ ρ.free, g (ρ.fixed ∪ Prod.map id τ '' X) = g (ρ.fixed ∪ X)

/-- The full rectangle on the rows `A` and the columns `B`. -/
def rect (A : Finset U) (B : Finset V) : Set (U × V) := {c | c.1 ∈ A ∧ c.2 ∈ B}

/-- The restriction `ρ` is symmetric with free rows `A` and free columns `B`: its free cells form
the rectangle `A × B`, its free rows are interchangeable, and so are its free columns. -/
structure IsSymmetric (g : Set (U × V) → Bool) (ρ : Restriction (Set (U × V)))
    (A : Finset U) (B : Finset V) : Prop where
  free_eq : ρ.free = rect A B
  rows : RowsInterchangeable g ρ A
  cols : ColsInterchangeable g ρ B

/-- The rows of the closed neighbourhood `N_P[X]` of the line set `X` with rows `A` and
columns `B`. -/
def nbhdRows (P : Set (U × V)) (A : Finset U) (B : Finset V) : Set U :=
  {u | u ∈ A ∨ ∃ v ∈ B, (u, v) ∈ P}

/-- The columns of the closed neighbourhood `N_P[X]` of the line set `X` with rows `A` and
columns `B`. -/
def nbhdCols (P : Set (U × V)) (A : Finset U) (B : Finset V) : Set V :=
  {v | v ∈ B ∨ ∃ u ∈ A, (u, v) ∈ P}

/-- The block height `a = ⌈p/√q⌉`. -/
noncomputable def blockHeight (p q : ℕ) : ℕ := ⌈(p : ℝ) / Real.sqrt q⌉₊

/-- The standard block width `b = ⌈√q⌉`. -/
noncomputable def blockWidth (q : ℕ) : ℕ := ⌈Real.sqrt q⌉₊

/-- The standing assumption of Section 6 with an explicit constant: `p ≤ q`, and `g` is a nontrivial
increasing bipartite graph property on `p` rows and `q` columns with `R_{1/3}(g) ≤ δ p √q`. -/
structure IsLowCostBip {p q : ℕ} (δ : ℝ) (g : Set (Fin p × Fin q) → Bool) : Prop where
  le : p ≤ q
  property : IsBipartiteProperty g
  monotone : Monotone g
  nontrivial : IsNontrivial g
  cost : (R g : ℝ) ≤ δ * (p * Real.sqrt q)

end RandAKR


