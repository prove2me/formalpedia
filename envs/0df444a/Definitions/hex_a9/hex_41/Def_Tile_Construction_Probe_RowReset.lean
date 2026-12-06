-- Prove2me | Definitions.hex_a9.hex_41.Def_Tile_Construction_Probe_RowReset
-- name    : Tile_Construction_Probe_RowReset
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T02:21:57.960219+00:00
-- url     : https://prove2.me/theorems/a941d70b-75b5-43c6-9387-d4fe633ead33
-- title:
--   Tile.Construction.Probe.RowReset
-- statement:
--   A `continue` probe row ends in the entry cut of the reset.
--
--   Definition layer of module `Tile.Construction.Probe.RowReset` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Probe/RowReset.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_4d.hex_7c.Def_Tile_Construction_Chain_DataCore
import Definitions.hex_43.hex_22.Def_Tile_Construction_Prefix_SealReceivers_grp

set_option autoImplicit false

namespace Tile.Construction.Probe.RowReset

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Word

open Tile.Checker.SegmentBoxes (Box Cover cornerBoxes sepAllB shift shiftBox segBox)

open Tile.Construction.Prefix.PathGeometry (polyline_drop_one_eq_pairSegments)

/-- The coordinate triple of a position. -/
def posCell (q : Position 3) : Cell := (q 0, q 1, q 2)

/-- The cells of the PROBE6 station geometry `g`. -/
def pgCells (g : ℕ) : List Cell := (pgeom g).map posCell

/-- The corner boxes of the station geometry of flags `p b w`. -/
def shapeBoxes (p b w : Bool) : List Box := cornerBoxes (probeCorners p b w).tail

/-- The corner boxes of all eight station geometries, each once: the lead and the hook
are shared. -/
def probeBoxes : List Box :=
  boxUnion ([false, true].flatMap fun p => [false, true].flatMap fun b =>
    [false, true].flatMap fun w => shapeBoxes p b w)

end Tile.Construction.Probe.RowReset


