-- Prove2me | Definitions.hex_fb.hex_63.Def_Tile_Checker_LocatedTree
-- name    : Tile_Checker_LocatedTree
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:24:48.330475+00:00
-- url     : https://prove2.me/theorems/fb6340b3-5189-4133-b688-a8d00c365d13
-- title:
--   Tile.Checker.LocatedTree
-- statement:
--   Position-indexed generated trees.
--
--   Definition layer of module `Tile.Checker.LocatedTree` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Checker/LocatedTree.lean

import Definitions.hex_6c.hex_0a.Def_Tile_Checker_IndexTree
import Mathlib.Data.List.Basic

set_option autoImplicit false

namespace Tile.Checker

/-- Intrinsically positioned data, with the interval length in the type.
The middle value has exactly the position determined by the left subtree. -/
inductive LocatedTree (D : Nat → Type) : Nat → Nat → Type where
  | leaf (lo : Nat) : LocatedTree D lo 0
  | node {lo nl nr : Nat} (left : LocatedTree D lo nl)
      (value : D (lo + nl)) (right : LocatedTree D (lo + nl + 1) nr) :
      LocatedTree D lo (nl + 1 + nr)

namespace LocatedTree

variable {D : Nat → Type} {α : Type}

/-- Render the positioned values, preserving the in-order sequence and
logarithmic lookup shape. Size annotations are derived from the type. -/
def render (f : (i : Nat) → D i → α) :
    {lo n : Nat} → LocatedTree D lo n → IndexTree.T α
  | _, _, .leaf _ => .leaf
  | _, _, @LocatedTree.node _ _ nl nr l v r =>
      .node (nl + 1 + nr) (render f l) (f _ v) (render f r)

end LocatedTree

end Tile.Checker


