-- Prove2me | Definitions.hex_d8.hex_a6.Def_Tile_Construction_Return_CdRegistration
-- name    : Tile_Construction_Return_CdRegistration
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T12:05:30.825841+00:00
-- url     : https://prove2.me/theorems/d8a6e8c5-9945-5780-9021-e46237cc3931
-- title:
--   Tile.Construction.Return.CdRegistration
-- statement:
--   SourceRegistration: births whose raw parent is a non-terminal CD role.
--
--   Definition layer of module `Tile.Construction.Return.CdRegistration` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Return/CdRegistration.lean

import Definitions.hex_df.hex_da.Def_Tile_Construction_Prefix_Source

set_option autoImplicit false

namespace Tile.Construction.Return.CdRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Return.RetNativeJ (rotD)

open Tile.Construction.Return.RetLabels (RetNs)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The installed transport of a reference C′/D′ move. -/
def placeMove (r : ReceiverContext code) (a : PhysicalMove 3
    Tile.Construction.Labels.CDprime.Port) :
    Tile.Construction.Passes.Out.OutgoingSource.StringMove :=
  (r.cdPlace hcode hseed a.1, Tile.Construction.Native.BoardS.nativeCd r.side a.2)

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end

end Tile.Construction.Return.CdRegistration


