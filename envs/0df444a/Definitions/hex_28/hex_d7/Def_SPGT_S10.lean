-- Prove2me | Definitions.hex_28.hex_d7.Def_SPGT_S10
-- name    : SPGT_S10
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T09:43:19.686067+00:00
-- url     : https://prove2.me/theorems/28d7b74f-8427-5826-8530-bdfa27f24e6d
-- title:
--   Prisms and hyperprisms (CRST Section 10 vocabulary)
-- statement:
--   Vocabulary for prisms and hyperprisms from Section 10 of Chudnovsky–Robertson–Seymour–Thomas, *The strong perfect graph theorem* (Ann. of Math. 2006).
--
--   Let three induced paths $R_1,R_2,R_3$ with ends $a_i,b_i$ form a prism $K$ with triangles $A=\{a_1,a_2,a_3\}$ and $B=\{b_1,b_2,b_3\}$.
--
--   1. A set $X$ **saturates** the prism if it contains at least two vertices of $A$ and at least two vertices of $B$; a vertex is **major** if its neighbourhood saturates the prism.
--   2. A set $X\subseteq V(K)$ is **local** if it is contained in some $V(R_i)$, in $A$, or in $B$.
--   3. The **attachments** in a set $S$ of a set $F$ are the vertices of $S$ with a neighbour in $F$.
--   4. The four outcomes of CRST 10.1 for a path $f_1\text{-}\cdots\text{-}f_n$ outside the prism: (1) $f_1$ has exactly two adjacent neighbours in $R_i$, $f_n$ exactly two adjacent neighbours in $R_j$ ($i\ne j$), no other edges to $K$; (2) $n\ge 2$, $f_1$ is complete to $A$, $f_n$ complete to $B$, no other edges; (3) $n\ge 2$, $f_1$ adjacent exactly to $a_i,a_j$ and $f_n$ exactly to $b_i,b_j$; (4) $f_1$ is adjacent to the two vertices of $A\setminus\{a_l\}$, $f_n$ has a neighbour in $V(R_l)\setminus\{a_l\}$, and apart from edges at $a_l$ there are no other edges to $K$ (also with the roles of $A$ and $B$ exchanged).
--   5. A **hyperprism** (CRST p. 124) consists of nine nonempty pairwise disjoint sets $A_i,C_i,B_i$ ($i=1,2,3$), with $S_i=A_i\cup C_i\cup B_i$, such that for $i\ne j$ the set $A_i$ is complete to $A_j$, $B_i$ is complete to $B_j$ and there are no other edges between $S_i$ and $S_j$; every vertex of $S_i$ lies on an $i$-**rung** (an induced path from $A_i$ to $B_i$ with interior in $C_i$); and some $1$-rung has even length. A set of vertices of the hyperprism is **local** if it is contained in one $S_i$, in $A_1\cup A_2\cup A_3$, or in $B_1\cup B_2\cup B_3$.
--
--   **Formalization Note.** The prism paths are lists `R i` with `a i` and `b i` their first and last vertices; the index set is `Fin 3`, so the paper's first index is `0`. `revP` reverses all three paths, exchanging the roles of the two triangles.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006), pp. 119-124 (Section 10)

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core

namespace SPGT.S10

open StrongPerfectGraph.Main SPGT

variable {V : Type*}

/-- The vertex set of the prism formed by the paths `R 0, R 1, R 2`. -/
def pverts (R : Fin 3 → List V) : Set V := {v | ∃ i, v ∈ R i}

/-- The paths of a prism read backwards (exchanging the two triangles). -/
def revP (R : Fin 3 → List V) : Fin 3 → List V := fun i => (R i).reverse

/-- The set of attachments in `S` of `F`: vertices of `S` with a neighbour in `F`. -/
def attach (G : SimpleGraph V) (S F : Set V) : Set V := {x | x ∈ S ∧ ∃ f ∈ F, G.Adj f x}

/-- `X` saturates the prism with triangles `{a i}` and `{b i}`: it contains at least two
vertices of each triangle. -/
def Saturates (a b : Fin 3 → V) (X : Set V) : Prop :=
  (∃ i j, i ≠ j ∧ a i ∈ X ∧ a j ∈ X) ∧ (∃ i j, i ≠ j ∧ b i ∈ X ∧ b j ∈ X)

/-- `v` is major with respect to the prism: its neighbour set saturates it. -/
def IsMajor (G : SimpleGraph V) (a b : Fin 3 → V) (v : V) : Prop :=
  Saturates a b {x | G.Adj v x}

/-- `X` is local with respect to the prism: contained in one path or in one triangle. -/
def IsLocal (R : Fin 3 → List V) (a b : Fin 3 → V) (X : Set V) : Prop :=
  (∃ i, X ⊆ {v | v ∈ R i}) ∨ X ⊆ Set.range a ∨ X ⊆ Set.range b

/-- Outcome 10.1.1 for a path `f`: its first vertex has exactly the two adjacent neighbours
`R i [t], R i [t+1]` in the prism, its last vertex exactly `R j [s], R j [s+1]` (`i ≠ j`), and
there are no other edges between `f` and the prism. -/
def Out1At (G : SimpleGraph V) (R : Fin 3 → List V) (i j : Fin 3) (t s : ℕ) (f : List V) :
    Prop :=
  i ≠ j ∧ t + 1 < (R i).length ∧ s + 1 < (R j).length ∧
    ∀ v ∈ f, ∀ k ∈ pverts R,
      (G.Adj v k ↔
        (f.head? = some v ∧ ((R i)[t]? = some k ∨ (R i)[t + 1]? = some k)) ∨
        (f.getLast? = some v ∧ ((R j)[s]? = some k ∨ (R j)[s + 1]? = some k)))

def Out1 (G : SimpleGraph V) (R : Fin 3 → List V) (f : List V) : Prop :=
  ∃ i j t s, Out1At G R i j t s f

/-- Outcome 10.1.2: `f` has at least two vertices, its first vertex is adjacent to the whole
triangle `{a i}`, its last vertex to the whole triangle `{b i}`, and there are no other edges
between `f` and the prism. -/
def Out2 (G : SimpleGraph V) (R : Fin 3 → List V) (a b : Fin 3 → V) (f : List V) : Prop :=
  2 ≤ f.length ∧
    ∀ v ∈ f, ∀ k ∈ pverts R,
      (G.Adj v k ↔ (f.head? = some v ∧ k ∈ Set.range a) ∨ (f.getLast? = some v ∧ k ∈ Set.range b))

/-- Outcome 10.1.3: `f` has at least two vertices, its first vertex is adjacent exactly to
`a i, a j`, its last vertex exactly to `b i, b j` (`i ≠ j`), and there are no other edges
between `f` and the prism. -/
def Out3 (G : SimpleGraph V) (R : Fin 3 → List V) (a b : Fin 3 → V) (f : List V) : Prop :=
  2 ≤ f.length ∧ ∃ i j, i ≠ j ∧
    ∀ v ∈ f, ∀ k ∈ pverts R,
      (G.Adj v k ↔ (f.head? = some v ∧ (k = a i ∨ k = a j)) ∨
        (f.getLast? = some v ∧ (k = b i ∨ k = b j)))

/-- Outcome 10.1.4 (with the triangle `{a i}` and the third path `R l`): the first vertex of
`f` is adjacent to the two vertices of the triangle other than `a l`, the last vertex has a
neighbour in `R l` other than `a l`, and apart from edges at `a l` there are no other edges
between `f` and the prism. -/
def Out4At (G : SimpleGraph V) (R : Fin 3 → List V) (a : Fin 3 → V) (l : Fin 3)
    (f : List V) : Prop :=
  ∃ i j, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧
    (∀ v, f.head? = some v → G.Adj v (a i) ∧ G.Adj v (a j)) ∧
    (∃ v k, f.getLast? = some v ∧ k ∈ R l ∧ k ≠ a l ∧ G.Adj v k) ∧
    ∀ v ∈ f, ∀ k ∈ pverts R, k ≠ a l → G.Adj v k →
      (f.head? = some v ∧ (k = a i ∨ k = a j)) ∨ (f.getLast? = some v ∧ k ∈ R l)

/-- Outcome 10.1.4 up to the symmetry exchanging the two triangles. -/
def Out4 (G : SimpleGraph V) (R : Fin 3 → List V) (a b : Fin 3 → V) (f : List V) : Prop :=
  ∃ l, Out4At G R a l f ∨ Out4At G (revP R) b l f

/-- An `i`-rung of a hyperprism: a path from `A` to `B` with interior in `C`. -/
def IsRung (G : SimpleGraph V) (A C B : Set V) (p : List V) : Prop :=
  IsInducedPath G p ∧ (∃ x, p.head? = some x ∧ x ∈ A) ∧ (∃ y, p.getLast? = some y ∧ y ∈ B) ∧
    ∀ v ∈ p.tail.dropLast, v ∈ C

/-- The side `S i = A i ∪ C i ∪ B i` of a hyperprism. -/
def hpS (A C B : Fin 3 → Set V) (i : Fin 3) : Set V := A i ∪ C i ∪ B i

/-- The vertex set of a hyperprism. -/
def hpV (A C B : Fin 3 → Set V) : Set V := {v | ∃ i, v ∈ hpS A C B i}

/-- A hyperprism (CRST p. 124): nine nonempty pairwise disjoint sets `A i, C i, B i`;
for `i ≠ j`, `A i` is complete to `A j`, `B i` is complete to `B j`, and there are no other
edges between `S i` and `S j`; every vertex of `S i` lies on an `i`-rung; and some `0`-rung
has even length. -/
def IsHyperprism (G : SimpleGraph V) (A C B : Fin 3 → Set V) : Prop :=
  (∀ i, (A i).Nonempty ∧ (C i).Nonempty ∧ (B i).Nonempty) ∧
  (∀ i, Disjoint (A i) (C i) ∧ Disjoint (A i) (B i) ∧ Disjoint (C i) (B i)) ∧
  (∀ i j, i ≠ j → Disjoint (hpS A C B i) (hpS A C B j)) ∧
  (∀ i j, i ≠ j → ∀ x ∈ hpS A C B i, ∀ y ∈ hpS A C B j,
    (G.Adj x y ↔ (x ∈ A i ∧ y ∈ A j) ∨ (x ∈ B i ∧ y ∈ B j))) ∧
  (∀ i, ∀ v ∈ hpS A C B i, ∃ p, IsRung G (A i) (C i) (B i) p ∧ v ∈ p) ∧
  (∃ p, IsRung G (A 0) (C 0) (B 0) p ∧ Even (p.length - 1))

/-- A set of vertices of a hyperprism is local: contained in one side `S i`, or in
`A 0 ∪ A 1 ∪ A 2`, or in `B 0 ∪ B 1 ∪ B 2`. -/
def HLocal (A C B : Fin 3 → Set V) (X : Set V) : Prop :=
  (∃ i, X ⊆ hpS A C B i) ∨ X ⊆ {v | ∃ i, v ∈ A i} ∨ X ⊆ {v | ∃ i, v ∈ B i}

end SPGT.S10


