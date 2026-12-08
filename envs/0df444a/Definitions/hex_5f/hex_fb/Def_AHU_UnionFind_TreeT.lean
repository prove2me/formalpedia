-- Prove2me | Definitions.hex_5f.hex_fb.Def_AHU_UnionFind_TreeT
-- name    : AHU_UnionFind_TreeT
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:51:45.527172+00:00
-- url     : https://prove2.me/theorems/5ffb8bd3-9deb-516b-8a40-545d10eefb2e
-- title:
--   The trees $T(k)$: every leaf at depth $k$, every vertex of height $h\ge1$ has $2^h$ sons
-- statement:
--   For $k\ge0$, $T(k)$ is the tree in which each leaf has depth $k$ and each vertex of height $h\ge1$ has $2^h$ sons. A vertex at depth $d\le k$ is addressed by the list $[a_d,\dots,a_1]$ of son indices from the root, where $a_{t+1}<2^{k-t}$ indexes a son of the vertex at depth $t$ (height $k-t$). The father deletes the first entry; the root is the empty list. The height of a vertex is $k-d$ and the leaves are the vertices of depth $k$.
--
--   **Formalization Note** The address encodes the tree: the root has $2^k$ sons, each the root of a copy of $T(k-1)$, as on p. 137.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), §4.7, p. 137 (definition of T(k))

import Mathlib

namespace AHU.UnionFind

/-!
# The trees `T(k)`

Aho, Hopcroft & Ullman (1974), §4.7, p. 137 (PDF 146), Definition: for `k ≥ 0`, `T(k)` is the
tree such that (1) each leaf of `T(k)` has depth `k`, (2) each vertex of height `h` has `2^h` sons,
`h ≥ 1`. The root of `T(k)` has `2^k` sons, each the root of a copy of `T(k − 1)`.

A vertex at depth `d` is addressed by the list of son indices on the path from the root, most
recent first: `[a_d, …, a_1]`, where `a_{t+1} < 2^{k−t}` is the index of the son taken at the
vertex of depth `t` (height `k − t`). Its father drops the head.
-/

/-- `TValid k l`: `l = [a_d, …, a_1]` addresses a vertex of `T(k)`: `d ≤ k` and the son taken at
depth `t` has index `< 2^{k−t}`. -/
def TValid (k : ℕ) : List ℕ → Prop
  | [] => True
  | a :: l => l.length < k ∧ a < 2 ^ (k - l.length) ∧ TValid k l

/-- The vertices of `T(k)`. -/
def TVertex (k : ℕ) : Type := {l : List ℕ // TValid k l}

/-- The father in `T(k)` (`none` at the root `[]`). -/
def tFather {k : ℕ} : TVertex k → Option (TVertex k)
  | ⟨[], _⟩ => none
  | ⟨_ :: l, hv⟩ => some ⟨l, hv.2.2⟩

/-- The height of a vertex of `T(k)`: `k − depth`. -/
def tHeight {k : ℕ} (x : TVertex k) : ℕ := k - x.1.length

/-- The leaves of `T(k)`: the vertices of depth `k`. -/
def IsTLeaf {k : ℕ} (x : TVertex k) : Prop := x.1.length = k

/-- The root of `T(2)` has `4` sons, e.g. `[3]`. -/
example : TValid 2 [3] := by simp [TValid]
example : ¬ TValid 2 [4] := by simp [TValid]
/-- A vertex of height `1` in `T(2)` has `2` sons. -/
example : TValid 2 [1, 3] ∧ ¬ TValid 2 [2, 3] := by simp [TValid]

end AHU.UnionFind


