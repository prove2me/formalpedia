-- Prove2me | Definitions.hex_22.hex_68.Def_Tile_Construction_Orientation_OrientationCertificate_part2
-- name    : Tile_Construction_Orientation_OrientationCertificate_part2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-28T11:23:29.350402+00:00
-- url     : https://prove2.me/theorems/22681e03-3da8-5934-a01a-358dad045462
-- title:
--   Tile.Construction.Orientation.OrientationCertificate (part 2)
-- statement:
--   Orientation cone: the sum of the landed blocks.
--
--   Part 2 of the definition layer of module `Tile.Construction.Orientation.OrientationCertificate` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: definitions, structures, instances and definition-supporting lemmas of the module that the Theorem 1.3 nodes need and the earlier parts do not contain, verbatim and in source order. It imports the earlier parts its declarations use and declares none of their names. It imports the statement(s) of `Tile_Construction_Orientation_OrientationCertificate_tile_mem`, which must be Proved before it is published.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/OrientationCertificate.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Theorems.hex_db.hex_29.Thm_Tile_Construction_Orientation_OrientationCertificate_tile_mem

set_option autoImplicit false

namespace Tile.Construction.Orientation.OrientationCertificate

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock ordinaryHead)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- The certificate tile of a source. -/
noncomputable def tile (s : Src) : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile :=
    ⟨tileRaw s, tile_mem s⟩

end Tile.Construction.Orientation.OrientationCertificate


