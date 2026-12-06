-- Prove2me | Definitions.hex_32.hex_6f.Def_Tile_Construction_Prefix_ReaderRetMiss
-- name    : Tile_Construction_Prefix_ReaderRetMiss
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T04:30:24.780218+00:00
-- url     : https://prove2.me/theorems/326fda85-1277-4a0e-b7b3-e89b249543f9
-- title:
--   Tile.Construction.Prefix.ReaderRetMiss
-- statement:
--   The odd Q6SER schedule misses the RET route.
--
--   Definition layer of module `Tile.Construction.Prefix.ReaderRetMiss` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/ReaderRetMiss.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_df.hex_56.Def_Tile_Construction_Prefix_ReaderChainMaterial

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderRetMiss

open Tile.ATAM Tile.Geometry

open Tile.Construction.Return.Generated Tile.Construction.Return.WinnerReturnForced

open Tile.Construction.Prefix.ReaderChainMaterial (qSchedule qgCells)

open Tile.Construction.Prefix.ReaderChainJoin (DeliveredInput)

open Tile.Construction.Probe.Word (val)

open Tile.Construction.Prefix.Q6serGen (qgeoOf)

/-- The RET template cells at a height-zero anchor. -/
def lowCells : List Cell := bPCells ++ bstopCells ++ [cprimeIn.cell]

/-- A Q6SER cell `u` of geometry `g` and a low RET cell `c` coincide at a column
offset allowed for `g`. -/
abbrev QRetBad (g : ℕ) (u c : Cell) : Prop :=
  u.2.1 = 17 + c.2.1 ∧ u.2.2 = c.2.2 - 14 ∧ (c.1 - u.1) % 32 = 0 ∧
    ((g ≤ 3 ∧ (c.1 - u.1) / 32 ≤ 2) ∨ (g = 4 ∧ (c.1 - u.1) / 32 = 3) ∨
      (5 ≤ g ∧ 4 ≤ (c.1 - u.1) / 32))

def qRetSep (g : ℕ) : Bool :=
  (qgCells g).all fun u => lowCells.all fun c => !decide (QRetBad g u c)

end Tile.Construction.Prefix.ReaderRetMiss


