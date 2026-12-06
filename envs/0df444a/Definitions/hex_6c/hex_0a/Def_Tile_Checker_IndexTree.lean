-- Prove2me | Definitions.hex_6c.hex_0a.Def_Tile_Checker_IndexTree
-- name    : Tile_Checker_IndexTree
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:09:00.097515+00:00
-- url     : https://prove2.me/theorems/6c0ab112-d156-4667-a1d1-2d0d084ba358
-- title:
--   Tile.Checker.IndexTree
-- statement:
--   Size-annotated index trees for kernel lookups.
--
--   Definition layer of module `Tile.Checker.IndexTree` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Checker/IndexTree.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Mathlib.Data.List.Basic

set_option autoImplicit false

namespace Tile.Checker.IndexTree

/-- A binary tree listing a finite sequence in order (left subtree, the node
value, right subtree); each node stores the length of the sequence it lists. -/
inductive T (α : Type) where
  | leaf : T α
  | node (size : Nat) (left : T α) (value : α) (right : T α) : T α

variable {α : Type}

/-- The stored size of a tree (`0` at a leaf). -/
def T.size : T α → Nat
  | .leaf => 0
  | .node n _ _ _ => n

/-- The sequence a tree lists. -/
def T.toList : T α → List α
  | .leaf => []
  | .node _ l v r => l.toList ++ v :: r.toList

/-- The size annotations are exact at every node. -/
def T.wfB : T α → Bool
  | .leaf => true
  | .node n l _ r => (n == l.size + 1 + r.size) && l.wfB && r.wfB

/-- Lookup by position, descending by the stored sizes. -/
def T.get? : T α → Nat → Option α
  | .leaf, _ => none
  | .node _ l v r, i =>
      if i < l.size then l.get? i
      else if i = l.size then some v
      else r.get? (i - l.size - 1)

theorem T.size_eq_length : ∀ (t : T α), t.wfB = true → t.size = t.toList.length
  | .leaf, _ => rfl
  | .node n l v r, h => by
      simp only [T.wfB, Bool.and_eq_true, beq_iff_eq] at h
      simp only [T.size, T.toList, List.length_append, List.length_cons]
      rw [h.1.1, T.size_eq_length l h.1.2, T.size_eq_length r h.2]
      omega

/-- **Tree lookup is list lookup.**  On a tree with exact size annotations,
`get? i` is the `i`-th element of `toList`. -/
theorem T.get?_eq : ∀ (t : T α), t.wfB = true → ∀ i, t.get? i = t.toList[i]?
  | .leaf, _, _ => rfl
  | .node n l v r, h, i => by
      simp only [T.wfB, Bool.and_eq_true, beq_iff_eq] at h
      have hl := T.size_eq_length l h.1.2
      simp only [T.get?, T.toList]
      split_ifs with h1 h2
      · rw [T.get?_eq l h.1.2 i, List.getElem?_append_left (by omega)]
      · rw [List.getElem?_append_right (by omega)]
        simp [h2, hl]
      · rw [T.get?_eq r h.2, List.getElem?_append_right (by omega)]
        have : i - l.toList.length = (i - l.size - 1) + 1 := by omega
        rw [this, List.getElem?_cons_succ]

end Tile.Checker.IndexTree


