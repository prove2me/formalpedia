-- Prove2me | Definitions.hex_23.hex_7d.Def_WeakTree3_definitions
-- name    : WeakTree3_definitions
-- status  : Definition
-- author  : @loader3229
-- created : 2026-12-10T11:15:56.947483+00:00
-- url     : https://prove2.me/theorems/237d94b6-5bb0-58df-b3af-9a1d4b4ecbac
-- title:
--   Weak tree(3): rooted trees and LCA-preserving embeddings
-- statement:
--   Address-based model of finite nonempty unlabeled unordered rooted trees and the weak-tree embedding (injective, meet-preserving, root need not map to root), bounded bad sequences with the zero-based budget i+4, and the ExactLength maximum-length predicate.
-- source:
--   Mark Giroux, arXiv:2601.19658 (2026), Theorem 8 / Conjecture 10 https://arxiv.org/abs/2601.19658 ; Zhiqiu Cao, Zhihu (2026-12-04) https://zhuanlan.zhihu.com/p/2112118673288839466 ; Dstty/weak-tree3 Lean repository https://github.com/Dstty/weak-tree3

import Std

/-! Statement of the weak unlabeled tree problem, independent of the finite
certificate. This file defines the target but does not claim to prove it. -/

namespace WeakTree3

/-- Child addresses; the empty address is the root. Child labels are just
local names and need not be consecutive or preserved by embeddings. -/
abbrev Address := List Nat

def Ancestor (u v : Address) : Prop := ∃ tail : Address, u ++ tail = v

/-- The longest common prefix, expressed by its universal property. -/
def Meet (w u v : Address) : Prop :=
  Ancestor w u ∧ Ancestor w v ∧ ∀ x, Ancestor x u → Ancestor x v → Ancestor x w

/-- A finite nonempty, prefix-closed set of addresses. List order has no role
in embedding, and the no-duplicates condition makes length count vertices. -/
structure RootedTree where
  vertices : List Address
  nodup : vertices.Nodup
  root : [] ∈ vertices
  prefixClosed : ∀ u v, v ∈ vertices → Ancestor u v → u ∈ vertices

abbrev Node (t : RootedTree) := { v : Address // v ∈ t.vertices }

/-- Injective maps preserving lowest common ancestors, without a requirement
that the root map to the root. These are the weak-tree embeddings. -/
def Embeds (s t : RootedTree) : Prop :=
  ∃ f : Node s → Node t,
    (∀ u v, f u = f v → u = v) ∧
    ∀ w u v, Meet w.val u.val v.val → Meet (f w).val (f u).val (f v).val

/-- Zero-based indexing: the first tree has budget 4 (the one-based rule is
`i + 3`). Badness forbids embeddings from any earlier tree into a later tree. -/
def BoundedBad {n : Nat} (t : Fin n → RootedTree) : Prop :=
  (∀ i : Fin n, (t i).vertices.length ≤ i.val + 4) ∧
  ∀ i j : Fin n, i < j → ¬ Embeds (t i) (t j)

/-- The endpoint claims are stated together but are not proved in this folder. -/
def ExactLength (N : Nat) : Prop :=
  (∃ t : Fin N → RootedTree, BoundedBad t) ∧
  ∀ n, (∃ t : Fin n → RootedTree, BoundedBad t) → n ≤ N

abbrev Tree3Target : Prop := ExactLength (3 * 2^48 - 8)

end WeakTree3


