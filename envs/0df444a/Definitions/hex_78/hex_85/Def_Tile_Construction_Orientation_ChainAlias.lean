-- Prove2me | Definitions.hex_78.hex_85.Def_Tile_Construction_Orientation_ChainAlias
-- name    : Tile_Construction_Orientation_ChainAlias
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T18:23:35.908008+00:00
-- url     : https://prove2.me/theorems/78855868-890d-5491-bbaa-f4fb4255407f
-- title:
--   Tile.Construction.Orientation.ChainAlias
-- statement:
--   Orientation cone, odd Q6 core: CHAIN children, the seal case, port exclusion for CHAIN roles.
--
--   Definition layer of module `Tile.Construction.Orientation.ChainAlias` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/ChainAlias.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_41.hex_8a.Def_Tile_Construction_Orientation_Projection_grp

set_option autoImplicit false

namespace Tile.Construction.Orientation.ChainAlias

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Prefix.ProbeTailRouteChainWire (W spellW)

open Tile.Construction.Prefix.ProbeTailRouteChainTyped (inF inW)

open Tile.Construction.Orientation.OddCore (Src tileRaw input)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- The odd-core source of a CHAIN role. -/
def ofChain (turn : Fin 4) : Tile.Construction.Passes.Lift.ChainStock.Role → Src
  | .inl r => .reset turn r
  | .inr (.inl r) => .ret turn r
  | .inr (.inr r) => .seal turn r

end Tile.Construction.Orientation.ChainAlias


