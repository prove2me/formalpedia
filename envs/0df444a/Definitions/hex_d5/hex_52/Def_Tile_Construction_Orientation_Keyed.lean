-- Prove2me | Definitions.hex_d5.hex_52.Def_Tile_Construction_Orientation_Keyed
-- name    : Tile_Construction_Orientation_Keyed
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:39:18.79266+00:00
-- url     : https://prove2.me/theorems/d552ed95-10c4-517f-8c2f-2b1f3ab3cfab
-- title:
--   Tile.Construction.Orientation.Keyed
-- statement:
--   Orientation cone, keyed returns: every installed keyed-return role.
--
--   Definition layer of module `Tile.Construction.Orientation.Keyed` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/Keyed.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_41.hex_8a.Def_Tile_Construction_Orientation_Projection_grp

set_option autoImplicit false

namespace Tile.Construction.Orientation.Keyed

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute (Key Port Role Index sourceFaces)

open Tile.Construction.Orientation.SelectKeyedFibre (renderKeyed)

open Tile.Construction.Orientation.SelectKeyedRoles (inputPort pred)

open Tile.Construction.Labels.SelExhaustion (σk)

open Tile.Construction.Passes.Out.BtermLiftJ (inDir)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Select.Select.Data.stock Tile.Construction.Select.Select.Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

/-- The block sources: every installed keyed-return role of every side. -/
inductive Src where
  | keyed (k : Fin 4) (idx : Index)

/-- The physical tile of a source. -/
def tileRaw : Src → PhysicalTile 3 String
  | .keyed k idx => renderKeyed k idx

/-- The designated input face of a source: its native predecessor. -/
def input : Src → Direction 3
  | .keyed k idx => pred k idx

end Tile.Construction.Orientation.Keyed


