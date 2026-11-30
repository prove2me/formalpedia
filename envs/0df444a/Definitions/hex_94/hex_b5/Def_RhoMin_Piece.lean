-- Prove2me | Definitions.hex_94.hex_b5.Def_RhoMin_Piece
-- name    : RhoMin_Piece
-- status  : Definition
-- author  : @Alejandro Lizardi
-- created : 2026-11-27T22:32:10.140752+00:00
-- url     : https://prove2.me/theorems/94b5fe1c-579c-40c6-aef1-862150b34c13
-- title:
--   Abstract chains, their port conditions, and the three path bounds of a block
-- statement:
--   **Chain data.** A number $K$ of pieces, a finite set $X$ of positions (natural numbers), and for each index $j$ a **joint** $z_j$, two **gates** $a_j, b_j$, two **corners** $c_j, w_j$ and an **interior block** $I_j$, a finite set of positions. The $j$-th **piece** is
--
--   $$
--   M_j = \{a_j, b_j\} \cup I_j .
--   $$
--
--   **Chain conditions.** For a digraph $A$ on the natural numbers, the data form a **chain** if:
--
--   1. every position of $X$ is the joint $z_0$, or lies in a piece $M_j$, or is a joint $z_{j+1}$, for some $j < K$;
--   2. distinct pieces are disjoint, no joint $z_i$ with $i \le K$ lies in a piece, and the joints $z_0, \dots, z_K$ are distinct;
--   3. for $j < K$ the gates $a_j, b_j$ are distinct and do not lie in $I_j$;
--   4. (ports) for $j < K$ and positions $u, v \in X$ with an arc $u \to v$: if the arc enters $M_j$ from outside it is $z_j \to a_j$ or $z_{j+1} \to b_j$; if it leaves $M_j$ it is $a_j \to z_{j+1}$ or $b_j \to z_j$; if it enters $I_j$ from outside it is $a_j \to w_j$ or $b_j \to c_j$; if it leaves $I_j$ it is $c_j \to a_j$ or $w_j \to b_j$.
--
--   **Three bounds of a block.** Let $S$ be a finite set of positions with corners $c, w$, and call a repetition-free walk of $A$ with all vertices in $S$ a path in $S$.
--
--   1. $R$ **bounds the paths** of $S$ if every path in $S$ has at most $R$ vertices.
--   2. $L$ **bounds the corner paths** of $S$ if every path in $S$ with an end at $c$ or at $w$ has at most $L$ vertices.
--   3. $M$ **bounds the corner pairs** of $S$ if any two vertex-disjoint paths in $S$, the first with an end at $c$ and the second with an end at $w$, have at most $M$ vertices in total.
--
--   The chain conditions are exactly what the analysis of paths in a chain of gadgets uses, and the three bounds are the quantities that the recurrences control.
--
--   **Formalization Note** The quantities $R(S)$, $L(S)$, $M(S)$ of the paper are exact maxima; here they appear as the upper-bound predicates `BoundR`, `BoundL`, `BoundM`. The chain data do not require the corners to lie in the block.
-- source:
--   "The longest properly coloured path in the union of two Hamiltonian paths has logarithmic order", draft paper, 2026 (unpublished; no public link yet), pp. 6-7, Section 4.2 (Names and arcs), Corollary 4.6 (Ports) and Section 4.3 (Three quantities of a block)

import Definitions.hex_c0.hex_57.Def_RhoMin_Dir
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count

namespace RhoMin

structure ChainData where
  K : ℕ
  z : ℕ → ℕ
  a : ℕ → ℕ
  b : ℕ → ℕ
  c : ℕ → ℕ
  w : ℕ → ℕ
  I : ℕ → Finset ℕ
  X : Finset ℕ

def ChainData.M (C : ChainData) (j : ℕ) : Finset ℕ := insert (C.a j) (insert (C.b j) (C.I j))

structure IsChain (A : ℕ → ℕ → Prop) (C : ChainData) : Prop where
  cover : ∀ x ∈ C.X, x = C.z 0 ∨ ∃ j < C.K, x ∈ C.M j ∨ x = C.z (j + 1)
  Mdisj : ∀ i < C.K, ∀ j < C.K, i ≠ j → ∀ x, x ∈ C.M i → x ∉ C.M j
  zM : ∀ i ≤ C.K, ∀ j < C.K, C.z i ∉ C.M j
  zne : ∀ i ≤ C.K, ∀ j ≤ C.K, C.z i = C.z j → i = j
  aI : ∀ j < C.K, C.a j ∉ C.I j
  bI : ∀ j < C.K, C.b j ∉ C.I j
  ab : ∀ j < C.K, C.a j ≠ C.b j
  inM : ∀ j < C.K, ∀ u v, u ∈ C.X → v ∈ C.X → u ∉ C.M j → v ∈ C.M j → A u v →
    (u = C.z j ∧ v = C.a j) ∨ (u = C.z (j + 1) ∧ v = C.b j)
  outM : ∀ j < C.K, ∀ u v, u ∈ C.X → v ∈ C.X → u ∈ C.M j → v ∉ C.M j → A u v →
    (u = C.a j ∧ v = C.z (j + 1)) ∨ (u = C.b j ∧ v = C.z j)
  inI : ∀ j < C.K, ∀ u v, u ∈ C.X → v ∈ C.X → u ∉ C.I j → v ∈ C.I j → A u v →
    (u = C.a j ∧ v = C.w j) ∨ (u = C.b j ∧ v = C.c j)
  outI : ∀ j < C.K, ∀ u v, u ∈ C.X → v ∈ C.X → u ∈ C.I j → v ∉ C.I j → A u v →
    (u = C.c j ∧ v = C.a j) ∨ (u = C.w j ∧ v = C.b j)

/-- Every directed simple path inside `S` has at most `R` vertices. -/
def BoundR (A : ℕ → ℕ → Prop) (S : Finset ℕ) (R : ℕ) : Prop :=
  ∀ l : List ℕ, l.Nodup → Walk A l → (∀ x ∈ l, x ∈ S) → l.length ≤ R

/-- Every directed simple path inside `S` with an end at a corner has at most `L` vertices. -/
def BoundL (A : ℕ → ℕ → Prop) (S : Finset ℕ) (c w L : ℕ) : Prop :=
  ∀ l : List ℕ, l.Nodup → Walk A l → (∀ x ∈ l, x ∈ S) → (IsEnd c l ∨ IsEnd w l) → l.length ≤ L

/-- Two disjoint directed simple paths inside `S`, one with an end at `c`, one with an end at `w`, have
at most `M` vertices together. -/
def BoundM (A : ℕ → ℕ → Prop) (S : Finset ℕ) (c w M : ℕ) : Prop :=
  ∀ l₁ l₂ : List ℕ, l₁.Nodup → l₂.Nodup → Walk A l₁ → Walk A l₂ → (∀ x ∈ l₁, x ∈ S) →
    (∀ x ∈ l₂, x ∈ S) → (∀ x ∈ l₁, x ∉ l₂) → IsEnd c l₁ → IsEnd w l₂ → l₁.length + l₂.length ≤ M
end RhoMin


