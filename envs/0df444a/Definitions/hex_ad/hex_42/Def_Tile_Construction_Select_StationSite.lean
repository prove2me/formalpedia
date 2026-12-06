-- Prove2me | Definitions.hex_ad.hex_42.Def_Tile_Construction_Select_StationSite
-- name    : Tile_Construction_Select_StationSite
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:21:50.496275+00:00
-- url     : https://prove2.me/theorems/ad42cc2c-a076-5b9d-b925-a866eb929409
-- title:
--   Tile.Construction.Select.StationSite
-- statement:
--   Old SELECT stations at sites of the delivery (AMB-PA item A, M3 §7.3).
--
--   Definition layer of module `Tile.Construction.Select.StationSite` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/StationSite.lean

import Definitions.hex_7f.hex_66.Def_Tile_Construction_Select_TrunkConsistent

set_option autoImplicit false

namespace Tile.Construction.Select.StationSite

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion EntryRef cbpData CbpColumn)

open Tile.Construction.Select.PrefixEffect (EffectPath OutputPath namedTakeB)

open Tile.Construction.Select.ContinuationConsistent (fullRow selectedRows)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

section Selection

variable {cert : LineageCertificate code hcode hseed G alpha}
  {x : Position 2} {u : TileType 2 (GluePort code.Label)}

end Selection

/-- Lane A's position-distinct original row chain toward `bay`. -/
def chain {cert : LineageCertificate code hcode hseed G alpha} {x : Position 2}
    {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u) (bay : Fin 3) :
    List Tile.Construction.Intake.DeliveryLinks.Move :=
  Tile.Construction.Intake.DeliveryMoves.placed sel.role.frame
      ((List.finRange (sel.root.content.n+12)).flatMap
    (Tile.Construction.Select.TrunkConsistent.deliveryLevelMoves sel bay))

end

end Tile.Construction.Select.StationSite


