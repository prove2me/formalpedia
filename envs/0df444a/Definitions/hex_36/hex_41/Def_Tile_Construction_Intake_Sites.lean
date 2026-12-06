-- Prove2me | Definitions.hex_36.hex_41.Def_Tile_Construction_Intake_Sites
-- name    : Tile_Construction_Intake_Sites
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:10:46.188812+00:00
-- url     : https://prove2.me/theorems/36416023-4ff0-5d1d-b787-3898a0bb3797
-- title:
--   Tile.Construction.Intake.Sites
-- statement:
--   M4 §2.2: the intake sites are pairwise distinct (`IntakeFunctional`).
--
--   Definition layer of module `Tile.Construction.Intake.Sites` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Intake/Sites.lean

import Definitions.hex_66.hex_ef.Def_Tile_Construction_Progress_CaseHeadNoClaim

set_option autoImplicit false

namespace Tile.Construction.Intake.Sites

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Progress.CaseHeadNoClaim

open Tile.Construction.Model.ServiceInstallLayout (opp)

open Tile.Construction.Chain.RetentionHome (Lz hz)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The Q6 columns of `I(c)`. -/
def q6Roles (hcode : code.Valid) (hseed : code.seed.length = 1) (c : ReceiverContext code) :
    List (ReceiverRole hcode hseed c) :=
  (List.finRange c.original.bits.length).flatMap fun column =>
    (List.finRange (c.q6Moves column).length).map fun i => .q6 column i

/-- The P5 part of `I(c)`: CHAIN, then PROBE/reset rows. -/
def p5Roles (hcode : code.Valid) (hseed : code.seed.length = 1) (c : ReceiverContext code) :
    List (ReceiverRole hcode hseed c) :=
  (List.finRange c.chainMoves.length).map (fun i => .chain i) ++
  ((List.finRange (c.height+1)).flatMap fun row =>
      (List.finRange (c.probeMoves hcode hseed row).length).map (fun i => .probe row i) ++
        resetRolesAt hcode hseed c row)

/-- The APEX bridge of `I(c)`. -/
def apexRoles (hcode : code.Valid) (hseed : code.seed.length = 1) (c : ReceiverContext code) :
    List (ReceiverRole hcode hseed c) :=
  (List.finRange 55).map (fun i => .apex i)

/-- A structural placement read in the lane of `c`. -/
def laneMove (hcode : code.Valid) (hseed : code.seed.length = 1) (c : ReceiverContext code)
    (pl : (simulator code hcode hseed).Placement) :
        Tile.Construction.Passes.Out.OutgoingSource.StringMove :=
  (c.place pl.position, pl.tile)

/-- PROBE row `k`, followed by its reset when `k` is below the height. -/
def rowMoves (hcode : code.Valid) (hseed : code.seed.length = 1) (c : ReceiverContext code)
    (k : ℕ) : List Tile.Construction.Passes.Out.OutgoingSource.StringMove :=
  ((Tile.Construction.Prefix.ProbeTailDrivers.rowDriverS c.side c.C c.M c.fields.ds k).passSchedule
      (simulator code hcode hseed) Tile.Construction.Prefix.ProbeState.State.head
          (c.probeWord k)).map
    (laneMove hcode hseed c) ++
  (if k < c.height then
    (Tile.Construction.Prefix.ProbeTailDrivers.resetScheduleAtS (simulator code hcode hseed)
      (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds k) c.side
          (Tile.Construction.Probe.RowFrame.rowParity k)
      (Tile.Construction.Probe.RowFrame.probeTail c.fields.ds k).length).map
          (laneMove hcode hseed c)
  else [])

section Apex

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.RetNativeJ

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

end Apex

end

end Tile.Construction.Intake.Sites


