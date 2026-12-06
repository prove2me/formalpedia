-- Prove2me | Definitions.hex_55.hex_a2.Def_Tile_Construction_Select_BF2oSelect
-- name    : Tile_Construction_Select_BF2oSelect
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T02:17:17.215397+00:00
-- url     : https://prove2.me/theorems/55a265ef-5ccb-425f-ba20-782e883f048a
-- title:
--   Tile.Construction.Select.BF2oSelect
-- statement:
--   The SELECT pass on the BF2o table (side `d = 2`, parity `o`).
--
--   Definition layer of module `Tile.Construction.Select.BF2oSelect` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/BF2oSelect.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_2f.hex_57.Def_Tile_Construction_Select_SelectTransfer
import Definitions.hex_24.hex_69.Def_Tile_Construction_Select_BF2oInstance
import Definitions.hex_c2.hex_03.Def_Tile_Construction_Select_PhysicalCarriedWord_part2

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2o

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SelectionAutomaton (Act)

/-- The SELECT code table with (phase, signature) keys. -/
def selCodeS : SelCode := selCode.map fun x => ((x.1, x.2.1), x.2.2)

theorem sel_headerCheck : data.selHeaderCheckB selCodeS selStart = true :=
  tables_agree.selHeaderCheckB (by decide) BF.selTable.sel_header

theorem sel_start : selStart < data.n := by decide +kernel

end Tile.Construction.Select.Select.BF2o


