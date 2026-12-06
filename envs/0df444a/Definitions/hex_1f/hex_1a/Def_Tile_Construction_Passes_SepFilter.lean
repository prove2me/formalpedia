-- Prove2me | Definitions.hex_1f.hex_1a.Def_Tile_Construction_Passes_SepFilter
-- name    : Tile_Construction_Passes_SepFilter
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T02:20:04.707046+00:00
-- url     : https://prove2.me/theorems/1f1a54ea-dcba-40f1-bd5f-7a05f924d764
-- title:
--   Tile.Construction.Passes.SepFilter
-- statement:
--   Reducing a `sepX` check to the cells that can clash.
--
--   Definition layer of module `Tile.Construction.Passes.SepFilter` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/SepFilter.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_4d.hex_7c.Def_Tile_Construction_Chain_DataCore

set_option autoImplicit false

namespace Tile.Construction.Chain.Chain

/-- A number determined by `y`, `z` and `x mod 32` of a cell. -/
def clashKey (c : Cell) : ℕ :=
  (c.1 % 32).toNat + 32 * (c.2.2 + 8).toNat + 1024 * (c.2.1 + 64).toNat

/-- The bit mask of the keys of a list of cells. -/
def clashMask (L : List Cell) : ℕ := L.foldl (fun m c => m ||| 2 ^ clashKey c) 0

end Tile.Construction.Chain.Chain


