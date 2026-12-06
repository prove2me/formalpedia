-- Prove2me | Definitions.hex_88.hex_3d.Def_Tile_Construction_Select_BF1oSelect_part2
-- name    : Tile_Construction_Select_BF1oSelect_part2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-24T15:58:27.466995+00:00
-- url     : https://prove2.me/theorems/883d73ab-ae0b-49d4-ade6-640123d8229e
-- title:
--   Tile.Construction.Select.BF1oSelect (part 2)
-- statement:
--   The SELECT pass on the BF1o table (side `d = 1`, parity `o`).
--
--   Part 2 of the definition layer of module `Tile.Construction.Select.BF1oSelect` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: definitions, structures, instances and definition-supporting lemmas of the module that the Theorem 1.3 nodes need and the earlier parts do not contain, verbatim and in source order. It imports the earlier parts its declarations use and declares none of their names. It imports the statement(s) of `Tile_Construction_Select_Select_BF1o_sel_scanCheck`, `Tile_Construction_Select_Select_BF1o_sel_headerCheck`, `Tile_Construction_Select_Select_BF1o_sel_endCheck`, which must be Proved before it is published.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/BF1oSelect.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Theorems.hex_d9.hex_a6.Thm_Tile_Construction_Select_Select_BF1o_sel_scanCheck
import Definitions.hex_f1.hex_6b.Def_Tile_Construction_Select_BF1oInstance
import Theorems.hex_02.hex_a0.Thm_Tile_Construction_Select_Select_BF1o_sel_headerCheck
import Theorems.hex_98.hex_f8.Thm_Tile_Construction_Select_Select_BF1o_sel_endCheck

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1o

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SelectionAutomaton (Act)

/-- **The BF1o table is a certified SELECT table.** -/
def selTable : BFSelectTable where
  base := table
  selStart := selStart
  selCode := selCodeS
  sel_scan := sel_scanCheck
  sel_end := sel_endCheck
  sel_header := sel_headerCheck
  sel_start := sel_start

end Tile.Construction.Select.Select.BF1o


