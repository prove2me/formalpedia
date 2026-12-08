-- Prove2me | Definitions.hex_09.hex_d5.Def_AHU_UnionFind_PartialFind
-- name    : AHU_UnionFind_PartialFind
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:53:26.993115+00:00
-- url     : https://prove2.me/theorems/09d5afa6-9895-5412-9303-451ab201cd5c
-- title:
--   Partial FIND $\mathrm{PF}(v,w)$ of length $L$ and sequences of partial FINDs
-- statement:
--   Let $v=v_0,v_1,\dots,v_m,w$ be the path from $v$ to its ancestor $w$ ($w$ need not be the root). $\mathrm{PF}(v,w)$ makes each of $v_0,\dots,v_{m-1}$ a son of $w$; its **length** is $m+1$, the number of edges of the path (length $0$ if $v=w$). For a father map $f$, `pf f v L` is the father map after the PF of length $L$ from $v$, i.e. with $w$ the $L$-th ancestor of $v$.
--
--   `PFSeq c ord f`: starting from $f$, a PF of length $c$ can be performed on each vertex of the list ord in turn — at its turn each vertex has an ancestor at distance $c$ in the current forest, and the PF acts on the forest left by the previous ones.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), §4.7, p. 136 (partial FIND)

import Mathlib
import Definitions.hex_93.hex_e7.Def_AHU_UnionFind_Forest

namespace AHU.UnionFind

/-!
# Partial FIND

Aho, Hopcroft & Ullman (1974), §4.7, p. 136 (PDF 145): let `v, v₁, …, v_m, w` be a path from a
vertex `v` to an ancestor `w` (not necessarily the root). `PF(v, w)` makes each of
`v, v₁, …, v_{m−1}` sons of `w`; this partial FIND has *length* `m + 1` (length `0` if `v = w`).

A PF of length `L` from `v` is `PF(v, w)` with `w = anc f v L` (the path has `L` edges); it
re-points `anc f v j` to `w` for `j < L − 1`.
-/

/-- The father map after `PF(v, w)`, `w` the `L`-th ancestor of `v` (a PF of length `L`). -/
noncomputable def pf {V : Type*} (f : V → Option V) (v : V) (L : ℕ) : V → Option V := by
  classical
  exact fun x => if ∃ j : ℕ, j + 1 < L ∧ anc f v j = some x then anc f v L else f x

/-- `PFSeq c ord f`: starting from the father map `f`, a PF of length `c` can be performed on
each vertex of `ord` in turn (each vertex has, at its turn, an ancestor at distance `c` in the
current forest), each PF acting on the forest left by the previous ones. -/
def PFSeq {V : Type*} (c : ℕ) : List V → (V → Option V) → Prop
  | [], _ => True
  | v :: rest, f => (anc f v c).isSome ∧ PFSeq c rest (pf f v c)

end AHU.UnionFind


