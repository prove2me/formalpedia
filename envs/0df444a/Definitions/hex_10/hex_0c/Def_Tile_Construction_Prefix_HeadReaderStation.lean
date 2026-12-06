-- Prove2me | Definitions.hex_10.hex_0c.Def_Tile_Construction_Prefix_HeadReaderStation
-- name    : Tile_Construction_Prefix_HeadReaderStation
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T18:23:41.465827+00:00
-- url     : https://prove2.me/theorems/100c73d1-48a2-5753-9719-e323d42e28a7
-- title:
--   Tile.Construction.Prefix.HeadReaderStation
-- statement:
--   The odd HEAD reader chain is the odd Q6SER station of the `head` state.
--
--   Definition layer of module `Tile.Construction.Prefix.HeadReaderStation` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/HeadReaderStation.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_41.hex_8a.Def_Tile_Construction_Orientation_Projection_grp

set_option autoImplicit false

namespace Tile.Construction.Prefix.HeadReaderStation

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Prefix.StationRoute

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Orientation.OddCore (Src tileRaw input Case)

theorem one_lt (s : State) (b : Bool) : 1 < (route s b).length := by
  have := len_gt s b; omega

/-- The HEAD LN0 source of frame `turn`. -/
def lnSrc (turn : Fin 4) : Src := .station turn .head false 1 (one_lt .head false)

end Tile.Construction.Prefix.HeadReaderStation


