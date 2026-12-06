-- Prove2me | Definitions.hex_f5.hex_2e.Def_Tile_Construction_Origin_Orient
-- name    : Tile_Construction_Origin_Orient
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T06:50:42.175038+00:00
-- url     : https://prove2.me/theorems/f52efa5e-37bb-5d07-8768-5f63f25cc7bd
-- title:
--   Tile.Construction.Origin.Orient
-- statement:
--   ORIGIN: the input faces, computed from the installed rows.
--
--   Definition layer of module `Tile.Construction.Origin.Orient` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Origin/Orient.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_1f.hex_b9.Def_Tile_Construction_Origin_Codebook

set_option autoImplicit false

namespace Tile.Construction.Origin.Orient

open Tile.Checker.IndexTree

open Tile.Checker.TreeStock (TileRow blankRow)

open Tile.Construction.Family.OriginEProbeData (nativeRowsTree)

open Tile.Construction.Origin.Codebook (rcRows cS cG)

/-- The row with number `i`. -/
def rowAt (i : Nat) : TileRow :=
  if i < 17842 then (nativeRowsTree.get? i).getD blankRow else rcRows.getD (i - 17842) blankRow

/-- The sender face of code `c` in a sender mask (`6`: not sent). -/
def outAtM (m c : Nat) : Nat :=
  if (m >>> (3 * c)) % 8 = 0 then 6 else (m >>> (3 * c)) % 8 - 1

end Tile.Construction.Origin.Orient


