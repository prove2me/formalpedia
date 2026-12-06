-- Prove2me | Definitions.hex_1b.hex_8c.Def_Tile_Construction_Reset_Registration
-- name    : Tile_Construction_Reset_Registration
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:50:00.370073+00:00
-- url     : https://prove2.me/theorems/1b8c05d0-077c-4901-aef7-dff794a77819
-- title:
--   Tile.Construction.Reset.Registration
-- statement:
--   Definitions of `Tile.Construction.Reset.Registration`.
--
--   Definition layer of module `Tile.Construction.Reset.Registration` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Reset/Registration.lean

import Definitions.hex_ae.hex_16.Def_Tile_Construction_Intake_ReceiverCube_grp

set_option autoImplicit false

namespace Tile.Construction.Reset.Registration

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.FrameZero.ProbeTailOwnFibre (turn)

open Tile.Construction.Passes.Driver

open Tile.Construction.FrameZero.Probe (keepReset)

open Tile.Construction.Prefix.ProbeReader (Label labelSpell rawTile)

open Tile.Construction.Prefix.ProbeResetLN (Role Port typedFaces faces spell)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

/-- This computes an existing row index, preserving the receiver context. -/
def nextResetRow (c : ReceiverContext code) (row : Fin c.height) :
    Fin (c.height + 1) :=
  ⟨row.val + 1, Nat.succ_lt_succ row.isLt⟩

theorem probe_nonempty (c : ReceiverContext code)
    (row : Fin (c.height + 1)) :
    0 < (c.probeMoves hcode hseed row).length := by
  have hh := Tile.Construction.Intake.Parents.context_probe_head
    (hcode := hcode) (hseed := hseed) c row
  cases hl : c.probeMoves hcode hseed row with
  | nil => rw [hl] at hh; cases hh
  | cons a tail => simp

/-- A selector over the original bounded source indices; no source model is changed. -/
def resetAfter (c : ReceiverContext code) (row : Fin c.height)
    (i : Fin (c.resetMoves hcode hseed row).length) :
    ReceiverRole hcode hseed c :=
  if hn : i.val + 1 < (c.resetMoves hcode hseed row).length then
    .reset row ⟨i.val + 1, hn⟩
  else
    .probe (nextResetRow c row)
      ⟨0, probe_nonempty (hcode := hcode) (hseed := hseed) c
        (nextResetRow c row)⟩

open Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Probe.ResetFaces (rIn)

open Tile.Construction.Reset.ForwardChain (placedSourceMove laneMove resetPass)

def headOrigin (c : ReceiverContext code) (row : Fin c.height) : Position 3 :=
  Position.translate (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds row.val)
    (Tile.Construction.Chain.Chain.cellPos (Tile.Construction.Chain.Chain.col
      (-((Tile.Construction.Probe.RowFrame.probeTail c.fields.ds row.val).length : Int))))

def headAt (c : ReceiverContext code) (row : Fin c.height) (k : Fin 51) :
    PhysicalMove 3 String :=
  placedSourceMove c (headOrigin c row)
    (Tile.Construction.Reset.TailHead.headSourceMove (Tile.Construction.Probe.RowFrame.rowParity
        row.val) k)

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end

end Tile.Construction.Reset.Registration


