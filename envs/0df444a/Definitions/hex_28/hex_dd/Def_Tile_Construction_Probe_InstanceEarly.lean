-- Prove2me | Definitions.hex_28.hex_dd.Def_Tile_Construction_Probe_InstanceEarly
-- name    : Tile_Construction_Probe_InstanceEarly
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T03:26:50.847962+00:00
-- url     : https://prove2.me/theorems/28dd79cd-74c2-5b01-bf4f-475f1f62fa84
-- title:
--   Tile.Construction.Probe.Instance early part
-- statement:
--   One whole PROBE6 pass from a checked seed.
--
--   Definition layer of module `Tile.Construction.Probe.Instance` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the declarations of the module that the proofs of its theorem nodes use, placed before the first declaration that needs a theorem node, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Probe/Instance.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_89.hex_a6.Def_Tile_Construction_Prefix_ReaderInstance
import Definitions.hex_3f.hex_5b.Def_Tile_Construction_Prefix_ReaderProbeSeed

set_option autoImplicit false

namespace Tile.Construction.Probe.Instance

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.FiniteSeed

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.PrefixReader (tileOf)

open Tile.Construction.Probe.Word

open Tile.Construction.Prefix.ReaderInstance (manifestOf treeOf)

/-- The gate row of the seed (its first cell). -/
def gateRow : Nat := (probeSeedCells.head?.map Prod.snd).getD 0

end Tile.Construction.Probe.Instance


