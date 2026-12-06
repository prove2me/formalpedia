-- Prove2me | Definitions.hex_b7.hex_98.Def_Tile_Construction_Return_RetRegistration
-- name    : Tile_Construction_Return_RetRegistration
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T12:24:51.585863+00:00
-- url     : https://prove2.me/theorems/b7980fb7-7660-5873-a438-11e172375306
-- title:
--   Tile.Construction.Return.RetRegistration
-- statement:
--   SourceRegistration: births whose raw parent is a RET role.
--
--   Definition layer of module `Tile.Construction.Return.RetRegistration` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Return/RetRegistration.lean

import Definitions.hex_df.hex_da.Def_Tile_Construction_Prefix_Source

set_option autoImplicit false

namespace Tile.Construction.Return.RetRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Return.Generated (Label inventoryTileAt)

open Tile.Construction.Return.RetNativeJ (rotD fN)

open Tile.Construction.Return.RetResidue (fS)

open Tile.Construction.Return.RetLabels

open Tile.Construction.Race.Race55Source (BaseLabel Role nativeTile)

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

/-- The installed transport of a reference route move. -/
def placeMove (r : ReceiverContext code)
    (a : Position 3 × Tile.Construction.Return.Generated.PhysicalTile) :
        Tile.Construction.Passes.Out.OutgoingSource.StringMove :=
  ((r.retFrame hcode hseed).ρ a.1, fS 2 r.side a.2)

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end

end Tile.Construction.Return.RetRegistration


