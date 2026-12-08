-- Prove2me | Definitions.hex_93.hex_e7.Def_AHU_UnionFind_Forest
-- name    : AHU_UnionFind_Forest
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:51:30.731991+00:00
-- url     : https://prove2.me/theorems/93e7d97b-5bf3-5d85-b0a3-3f9748346a60
-- title:
--   Forests given by father pointers: ancestors, descendants, leaves, height and tree vertex sets
-- statement:
--   A forest on a vertex set $V$ is given by a father map $f:V\to V\cup\{\bot\}$ ($f(v)=\bot$: $v$ is a root, the book's FATHER$[v]=0$).
--
--   * The $d$-th ancestor: $\mathrm{anc}_f(v,0)=v$, $\mathrm{anc}_f(v,d+1)=f(\mathrm{anc}_f(v,d))$ ($\bot$ once the root has been passed).
--   * $w$ is a **descendant** of $v$ if $\mathrm{anc}_f(w,d)=v$ for some $d\ge0$, a **proper descendant** if for some $d\ge1$.
--   * $v$ is a **leaf** if no vertex has father $v$.
--   * The **height** of $v$ (for finite $V$) is the largest $d\le|V|$ such that some $w$ has $\mathrm{anc}_f(w,d)=v$: the length of a longest path from a descendant of $v$ up to $v$.
--   * The **tree vertex set** of $r$ is the set of descendants of $r$ (including $r$); for a root $r$ it is the tree of the forest with root $r$.
--
--   **Formalization Note** In a forest on $n$ vertices every upward path has fewer than $n$ edges, so bounding the distance by $|V|$ in the height changes nothing on the forests that occur (all forests produced by Algorithm 4.3 are acyclic).
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), §4.7, pp. 129–139 (forest data structure, height, descendants)

import Mathlib

namespace AHU.UnionFind

/-!
# Forests given by father pointers

Aho, Hopcroft & Ullman, *The Design and Analysis of Computer Algorithms* (1974), §4.7,
pp. 129–139 (PDF 138–148). A forest on a vertex type `V` is a father map `f : V → Option V`
(`FATHER[v] = 0` is `f v = none`, i.e. `v` is a root).
-/

/-- The `d`-th ancestor of `v`: `anc f v 0 = v`, `anc f v (d+1) = FATHER[anc f v d]`
(`none` once the path has passed the root). -/
def anc {V : Type*} (f : V → Option V) (v : V) : ℕ → Option V
  | 0 => some v
  | d + 1 => (anc f v d).bind f

/-- `w` is a descendant of `v` (reflexive): `v` lies on the path from `w` to its root. -/
def IsDesc {V : Type*} (f : V → Option V) (w v : V) : Prop :=
  ∃ d : ℕ, anc f w d = some v

/-- `w` is a proper descendant of `v`: `v` is reached from `w` in at least one father step. -/
def IsProperDesc {V : Type*} (f : V → Option V) (w v : V) : Prop :=
  ∃ d : ℕ, 0 < d ∧ anc f w d = some v

/-- `v` is a leaf: no vertex has `v` as its father. -/
def IsLeaf {V : Type*} (f : V → Option V) (v : V) : Prop :=
  ∀ w : V, f w ≠ some v

/-- The height of `v`: the length of a longest path from a descendant of `v` up to `v`
(a leaf has height `0`). In a forest on a finite vertex set every such path has fewer than
`card V` edges, so the greatest distance up to `card V` is the height. -/
noncomputable def height {V : Type*} [Fintype V] (f : V → Option V) (v : V) : ℕ := by
  classical
  exact Nat.findGreatest (fun d => ∃ w : V, anc f w d = some v) (Fintype.card V)

/-- The vertex set of the subtree rooted at `r`: all descendants of `r` (including `r`). For a
root `r` this is the tree of the forest with root `r`. -/
noncomputable def treeVerts {V : Type*} [Fintype V] (f : V → Option V) (r : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun w => IsDesc f w r)

example : anc (fun _ : Fin 3 => (none : Option (Fin 3))) 0 1 = none := rfl

end AHU.UnionFind


