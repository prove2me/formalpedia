-- Prove2me | Definitions.hex_33.hex_d4.Def_AHU_UnionFind_DFunction
-- name    : AHU_UnionFind_DFunction
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:54:49.419415+00:00
-- url     : https://prove2.me/theorems/33d46e01-172b-5ae5-b24d-8987a7e8b8af
-- title:
--   The function $D(c,l,h)$: least $k$ such that after any replacement of height-$h$ subtrees of $T(k)$ PFs of length $c$ succeed on every leaf
-- statement:
--   A **rooted tree** is a finite vertex set with a father map in which every vertex reaches the root and the root has no father. A **replacement** for $(k,h,l)$ chooses, for every vertex $u$ of $T(k)$ of height $h$, a rooted tree $R_u$ with exactly $l$ leaves and height at least $1$. The **resulting tree** has as vertices the vertices of $T(k)$ lying in no subtree rooted at a vertex of height $h$, together with the vertices of every $R_u$; fathers are as in $T(k)$ and in $R_u$, and the root of $R_u$ takes the place of $u$ (its father is the father of $u$ in $T(k)$).
--
--   $k$ has the **defining property of $D(c,l,h)$** if $k\ge h$ and, for every replacement, the leaves of the resulting tree can be listed, each exactly once, in an order in which a PF of length $c$ can be performed on each in turn. $D(c,l,h)=k$ (`IsD c l h k`) if $k$ is the smallest value with this property.
--
--   **Formalization Note** The requirement $k\ge h$ makes explicit that the definition replaces subtrees that exist; it is the reading under which the book's basis $D(1,l,h)=h$ (p. 138) holds. The order of the PFs is chosen, as in the proof of Lemma 4.5 ("we begin by performing the PF's on $l-1$ of the leaves of each substituted tree").
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), §4.7, p. 138 (definition of D(c, l, h))

import Mathlib
import Definitions.hex_93.hex_e7.Def_AHU_UnionFind_Forest
import Definitions.hex_5f.hex_fb.Def_AHU_UnionFind_TreeT
import Definitions.hex_09.hex_d5.Def_AHU_UnionFind_PartialFind

namespace AHU.UnionFind

/-!
# The function `D(c, l, h)`

Aho, Hopcroft & Ullman (1974), §4.7, p. 138 (PDF 147), Definition: `D(c, l, h)` is the smallest
value of `k` such that if we replace every subtree in `T(k)` whose root has height `h` by any tree
having `l` leaves and height at least 1, then we may perform a PF of length `c` on each leaf in the
resulting tree.

The resulting tree has as vertices the vertices of `T(k)` that lie in no replaced subtree (no
ancestor-or-self has height `h`, i.e. height `> h`, or every vertex when `k < h`) together with,
for each vertex `u` of height `h`, the vertices of the tree `R u` substituted for the subtree rooted
at `u`; the root of `R u` takes the place of `u` (its father is the father of `u` in `T(k)`).

The definition presupposes that `T(k)` has vertices of height `h`, i.e. `k ≥ h`: this is the
reading under which the book's basis `D(1, l, h) = h` (p. 138) holds, and it is part of `DProp`.
-/

/-- A finite rooted tree: a finite vertex type with a father map in which every vertex reaches
the root, and the root has no father. -/
structure RootedTree where
  V : Type
  father : V → Option V
  root : V
  finite : Finite V
  father_root : father root = none
  reach_root : ∀ v : V, IsDesc father v root

/-- A choice, for every vertex `u` of height `h` in `T(k)`, of a tree `R u` with `l` leaves and
height at least `1` (the root is not a leaf). -/
structure Replacement (k h l : ℕ) where
  R : {x : TVertex k // tHeight x = h} → RootedTree
  leaves : ∀ u, Nat.card {v : (R u).V // IsLeaf (R u).father v} = l
  height_pos : ∀ u, ∃ v : (R u).V, (R u).father v = some (R u).root

/-- A vertex `x` of `T(k)` lies in no subtree whose root has height `h`: its ancestors-or-self
have heights `tHeight x, …, k`, so this means `h < tHeight x` or `k < h`. -/
def Kept {k : ℕ} (h : ℕ) (x : TVertex k) : Prop := h < tHeight x ∨ k < h

/-- The vertices of the tree obtained from `T(k)` by the replacement `rep`. -/
def RVert {k h l : ℕ} (rep : Replacement k h l) : Type :=
  {x : TVertex k // Kept h x} ⊕ (Σ u : {x : TVertex k // tHeight x = h}, (rep.R u).V)

/-- The father in `T(k)` of a vertex of height `≥ h` or of any vertex when `k < h`; that father
is kept. -/
def upFather {k h : ℕ} :
    (x : TVertex k) → (h ≤ tHeight x ∨ k < h) → Option {y : TVertex k // Kept h y}
  | ⟨[], _⟩, _ => none
  | ⟨_ :: l, hv⟩, hx => some ⟨⟨l, hv.2.2⟩, by
      have h1 := hv.1
      simp only [Kept, tHeight, List.length_cons] at hx ⊢
      omega⟩

/-- The father map of the tree obtained from `T(k)` by the replacement `rep`. -/
def replFather {k h l : ℕ} (rep : Replacement k h l) : RVert rep → Option (RVert rep)
  | .inl x => (upFather x.1 (x.2.imp le_of_lt id)).map Sum.inl
  | .inr ⟨u, y⟩ =>
      match (rep.R u).father y with
      | some z => some (Sum.inr ⟨u, z⟩)
      | none => (upFather u.1 (Or.inl u.2.ge)).map Sum.inl

/-- `k` has the defining property of `D(c, l, h)`: `k ≥ h`, and for every replacement of the
height-`h` subtrees of `T(k)` by trees with `l` leaves and height `≥ 1`, the leaves of the resulting
tree can be listed (each once) in an order in which a PF of length `c` can be performed on each in
turn. -/
def DProp (c l h k : ℕ) : Prop :=
  h ≤ k ∧ ∀ rep : Replacement k h l, ∃ ord : List (RVert rep), ord.Nodup ∧
    (∀ v : RVert rep, IsLeaf (replFather rep) v ↔ v ∈ ord) ∧ PFSeq c ord (replFather rep)

/-- `D(c, l, h) = k`: `k` is the smallest value with the defining property. -/
def IsD (c l h k : ℕ) : Prop :=
  DProp c l h k ∧ ∀ k' < k, ¬ DProp c l h k'

end AHU.UnionFind


