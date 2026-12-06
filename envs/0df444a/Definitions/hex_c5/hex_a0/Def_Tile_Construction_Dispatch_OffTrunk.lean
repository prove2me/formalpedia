-- Prove2me | Definitions.hex_c5.hex_a0.Def_Tile_Construction_Dispatch_OffTrunk
-- name    : Tile_Construction_Dispatch_OffTrunk
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:34:07.13345+00:00
-- url     : https://prove2.me/theorems/c5a04762-cb3f-40b1-bd1f-7ba1422a979b
-- title:
--   Tile.Construction.Dispatch.OffTrunk
-- statement:
--   Off-trunk dispatch occurrences versus the SELECT/dispatch part of `pre` (AMB-PB, P17 part).
--
--   Definition layer of module `Tile.Construction.Dispatch.OffTrunk` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Dispatch/OffTrunk.lean

import Definitions.hex_95.hex_d5.Def_Tile_Construction_Intake_ProspectiveReceiver_grp

set_option autoImplicit false

namespace Tile.Construction.Dispatch.OffTrunk

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion EntryRef cbpData NativeFrame)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece CbpExit)

open Tile.Construction.Intake.DeliveryMoves (pieceMoves placed phaseMoves fanMoves trunkMoves delivery)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}
  {cert : LineageCertificate code hcode hseed G alpha} {x : Position 2}
  {u : TileType 2 (GluePort code.Label)}

/-- The FAN pieces of a root, with its canonical `done` proof. -/
def headM (root : Root) : List Tile.Construction.Intake.DeliveryLinks.Move :=
  pieceMoves (.fanHead root (Tile.Construction.Transport.BayWord.fanFinalState_done root))

def gateM (root : Root) (bay : Fin 3) : List Tile.Construction.Intake.DeliveryLinks.Move :=
  pieceMoves (.fanGate root (Tile.Construction.Transport.BayWord.fanFinalState_done root) bay)

/-- Everything of the delivery before the FAN head. -/
def commonM (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u) :
    List Tile.Construction.Intake.DeliveryLinks.Move :=
  Tile.Construction.Intake.DeliveryMoves.selectContinuation sel ++
    (((List.finRange (sel.root.content.n + 1)).flatMap (phaseMoves sel.root) ++
      (List.finRange 9).flatMap (Tile.Construction.Intake.DeliveryMoves.fupMoves sel.root)) ++
    (((List.finRange sel.root.fanWord.bits.length).flatMap fun c =>
        pieceMoves (.fanStation sel.root c)) ++
      pieceMoves (.fanReset sel.root (Tile.Construction.Transport.BayWord.fanFinalState_done
          sel.root))))

end

end Tile.Construction.Dispatch.OffTrunk


