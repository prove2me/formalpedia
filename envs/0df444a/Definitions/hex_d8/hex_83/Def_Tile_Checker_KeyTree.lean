-- Prove2me | Definitions.hex_d8.hex_83.Def_Tile_Checker_KeyTree
-- name    : Tile_Checker_KeyTree
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:15:09.246114+00:00
-- url     : https://prove2.me/theorems/d883d292-9633-4c14-9a5d-3f7e93c1bc5f
-- title:
--   Tile.Checker.KeyTree
-- statement:
--   Search trees keyed by natural numbers.
--
--   Definition layer of module `Tile.Checker.KeyTree` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Checker/KeyTree.lean

set_option autoImplicit false

namespace Tile.Checker

/-- A binary tree with a natural-number key at each node. -/
inductive KTree (α : Type) where
  | leaf
  | node (l : KTree α) (k : Nat) (v : α) (r : KTree α)

namespace KTree

variable {α : Type}

/-- The value at key `x` (search by key order). -/
def find : KTree α → Nat → Option α
  | .leaf, _ => none
  | .node l k v r, x => if x < k then l.find x else if x = k then some v else r.find x

/-- The entry with the largest key `≤ x` (search by key order). -/
def floor : KTree α → Nat → Option (Nat × α)
  | .leaf, _ => none
  | .node l k v r, x =>
      if x < k then l.floor x
      else match r.floor x with
        | some e => some e
        | none => some (k, v)

/-- The entries of the tree, in tree order. -/
def toList : KTree α → List (Nat × α)
  | .leaf => []
  | .node l k v r => l.toList ++ (k, v) :: r.toList

end KTree

end Tile.Checker


