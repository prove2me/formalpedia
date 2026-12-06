-- Prove2me | Definitions.hex_4d.hex_ca.Def_Tile_Construction_Seed_DesiredReceiver
-- name    : Tile_Construction_Seed_DesiredReceiver
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:48:33.693454+00:00
-- url     : https://prove2.me/theorems/4dcaaa54-ef00-5567-91bf-0a634bd8e080
-- title:
--   Tile.Construction.Seed.DesiredReceiver
-- statement:
--   The literal native singleton seed supplies a prospective receiver and.
--
--   Definition layer of module `Tile.Construction.Seed.DesiredReceiver` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Seed/DesiredReceiver.lean

import Definitions.hex_15.hex_6b.Def_Tile_Construction_Select_SeamLifts

set_option autoImplicit false

namespace Tile.Construction.Seed.DesiredReceiver

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef)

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

/-- The same delivered-input fields as the literal native seed word. -/
def input (branch : Fin 4) :=
  Tile.Construction.Intake.DeliveredContext.castInput
      (Tile.Construction.Intake.DeliveredContext.receiverC_eq code.tiles.length).symm
    (Tile.Construction.Intake.DeliveredContext.receiverM_eq code.tiles.length).symm
    (Tile.Construction.Seed.Input.seedInput code hcode code.tiles.length
      ((nativeSeedInput code hseed).tileId+1) (Tile.Construction.Seed.MacroSeedLane.sideIdx branch)
          rfl)

/-- A prospective context with the original native seed anchor, word, job
and version; only its future HEAD reference is supplied. -/
def context (branch : Fin 4) (futureHead : EntryRef) : ReceiverContext code where
  receiver := seedQ6Receiver code hseed branch
  side := Tile.Construction.Model.ServiceInstallLayout.opp
      (Tile.Construction.Seed.MacroSeedLane.sideIdx branch)
  original := seedQ6Word code hcode hseed branch
  gate := .seed (seedQ6GatePosition code hseed branch)
  head := futureHead
  fields := input (hcode := hcode) (hseed := hseed) branch
  word_eq := by
    exact Tile.Construction.Seed.Input.seedWord_eq_delivered code hcode code.tiles.length
      ((nativeSeedInput code hseed).tileId+1) (Tile.Construction.Seed.MacroSeedLane.sideIdx branch)
  sender_eq := by
    change (nativeSeedInput code hseed).origin=
      (Tile.Construction.Model.ServiceInstallLayout.incoming
        (Tile.Construction.Model.ServiceInstallLayout.destination
            ((nativeSeedInput code hseed).origin,Tile.Construction.Seed.MacroSeedLane.sideIdx
            branch))
        (Tile.Construction.Model.ServiceInstallLayout.receivingSide
            ((nativeSeedInput code hseed).origin,Tile.Construction.Seed.MacroSeedLane.sideIdx
            branch))).1
    rw [Tile.Construction.Model.ServiceInstallLayout.incoming_destination]
  shape := Tile.Construction.Select.SeamLifts.seedInput_shape code hcode code.tiles.length
    ((nativeSeedInput code hseed).tileId+1) (Tile.Construction.Seed.MacroSeedLane.sideIdx branch)
        rfl
  probe_eq := by
    exact (Tile.Construction.Intake.ReceiverCube.receiverProbe_eq code.tiles.length).symm

end

end Tile.Construction.Seed.DesiredReceiver


