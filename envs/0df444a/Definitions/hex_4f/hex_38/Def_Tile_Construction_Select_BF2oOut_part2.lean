-- Prove2me | Definitions.hex_4f.hex_38.Def_Tile_Construction_Select_BF2oOut_part2
-- name    : Tile_Construction_Select_BF2oOut_part2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T15:05:29.990321+00:00
-- url     : https://prove2.me/theorems/4f3869bb-c8b5-4113-bb9e-a9aa2ee53d09
-- title:
--   Tile.Construction.Select.BF2oOut (part 2)
-- statement:
--   The OUT pass on the BF2o table (side `d = 2`, parity `o`).
--
--   Part 2 of the definition layer of module `Tile.Construction.Select.BF2oOut` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: definitions, structures, instances and definition-supporting lemmas of the module that the Theorem 1.3 nodes need and the earlier parts do not contain, verbatim and in source order. It imports the earlier parts its declarations use and declares none of their names. It imports the statement(s) of `Tile_Construction_Select_Select_BF2o_out_endCheck`, `Tile_Construction_Select_Select_BF2o_out_scanCheck`, `Tile_Construction_Select_Select_BF2o_out_headerCheck`, which must be Proved before it is published.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/BF2oOut.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Theorems.hex_c7.hex_af.Thm_Tile_Construction_Select_Select_BF2o_out_endCheck
import Theorems.hex_53.hex_45.Thm_Tile_Construction_Select_Select_BF2o_out_scanCheck
import Definitions.hex_24.hex_69.Def_Tile_Construction_Select_BF2oInstance
import Theorems.hex_20.hex_13.Thm_Tile_Construction_Select_Select_BF2o_out_headerCheck

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2o

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

/-- **The BF2o table is a certified OUT table** (winner side `2`). -/
def outTable : BFOutTable where
  base := table
  side := ⟨side, by decide⟩
  outStart := outStart
  keyBterm := keyBterm
  outCode := outCode
  out_scan := out_scanCheck
  out_end := out_endCheck
  out_header := out_headerCheck
  out_start := by decide +kernel
  live := by decide +kernel

end Tile.Construction.Select.Select.BF2o


