-- Prove2me | Definitions.hex_f9.hex_44.Def_Tile_Construction_Select_BF1eSelect
-- name    : Tile_Construction_Select_BF1eSelect
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T23:38:47.628258+00:00
-- url     : https://prove2.me/theorems/f944063f-23a3-44db-b7bf-8e8fef5399b7
-- title:
--   Tile.Construction.Select.BF1eSelect
-- statement:
--   The SELECT pass on the BF1e table (side `d = 1`, parity `e`).
--
--   Definition layer of module `Tile.Construction.Select.BF1eSelect` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/BF1eSelect.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_17.hex_6e.Def_Tile_Construction_Select_TakeRealized_grp

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1e

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SelectionAutomaton (Act)

/-- The SELECT code table with (phase, signature) keys. -/
def selCodeS : SelCode := selCode.map fun x => ((x.1, x.2.1), x.2.2)

theorem sel_start : selStart < data.n := by decide +kernel

end Tile.Construction.Select.Select.BF1e


