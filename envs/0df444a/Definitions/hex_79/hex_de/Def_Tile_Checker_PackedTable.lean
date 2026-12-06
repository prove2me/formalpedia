-- Prove2me | Definitions.hex_79.hex_de.Def_Tile_Checker_PackedTable
-- name    : Tile_Checker_PackedTable
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:09:52.110301+00:00
-- url     : https://prove2.me/theorems/79de105f-d88c-4535-b78a-3dd439b5bc95
-- title:
--   Tile.Checker.PackedTable
-- statement:
--   Packed tables and chunked Boolean loops for kernel checks.
--
--   Definition layer of module `Tile.Checker.PackedTable` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Checker/PackedTable.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Tile.Checker.PackedTable

/-- A balanced binary tree whose leaves are natural-number literals. -/
inductive NTree where
  | leaf (v : ℕ)
  | node (l r : NTree)

/-- The leaf at index `i` of a tree whose left subtree holds `h` leaves (a power of
two, halved at each level). -/
noncomputable def NTree.get (t : NTree) : ℕ → ℕ → ℕ :=
  NTree.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun v _ _ => v)
    (fun _ _ gl gr h i => cond (Nat.ble h i) (gr (Nat.div h 2) (Nat.sub i h)) (gl (Nat.div h 2) i))
    t

/-- A packed table: entries of `width` bits, `per` entries per leaf, `half` leaves in
the left subtree of the root, `mask = 2 ^ width`. -/
structure Packed where
  tree : NTree
  half : ℕ
  width : ℕ
  per : ℕ
  mask : ℕ

/-- Entry `i` of a packed table. -/
noncomputable def Packed.get (P : Packed) (i : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight (P.tree.get P.half (Nat.div i P.per)) (Nat.mul P.width (Nat.mod i P.per)))
    P.mask

end Tile.Checker.PackedTable


