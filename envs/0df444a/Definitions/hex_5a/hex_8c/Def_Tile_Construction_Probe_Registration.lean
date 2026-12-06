-- Prove2me | Definitions.hex_5a.hex_8c.Def_Tile_Construction_Probe_Registration
-- name    : Tile_Construction_Probe_Registration
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:01:39.010966+00:00
-- url     : https://prove2.me/theorems/5a8c31f0-8632-56d6-961b-20e9a67ccb49
-- title:
--   Tile.Construction.Probe.Registration
-- statement:
--   Original PROBE-parent registration, preserving the complete emitted.
--
--   Definition layer of module `Tile.Construction.Probe.Registration` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Probe/Registration.lean

import Definitions.hex_ae.hex_16.Def_Tile_Construction_Intake_ReceiverCube_grp
import Definitions.hex_35.hex_de.Def_Tile_Construction_Probe_ReceiverEntryParents_grp

set_option autoImplicit false

namespace Tile.Construction.Probe.Registration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Prefix.ProbeState (State step)

open Tile.Construction.Prefix.ProbeReader (Label Parity rawTile readerPos readerPiece labelSpell)

open Tile.Construction.Prefix.ProbeStation (stationPiece forkTile)

open Tile.Construction.Probe.StationChain (TMove FLink)

open Tile.Construction.Probe.StationFaces (inF)

open Tile.Construction.Probe.Receivers (stile)

open Tile.Construction.FrameZero.ProbeTailOwnFibre (turn)

open Tile.Construction.Probe.TailRouteProbeDecoder (D)

open Tile.Construction.Intake.Parents (probeLast resetFirst context_probe_eq context_probe_head)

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

def pitch (k : Nat) : Position 3 := pos (-32 * (k : Int)) 0 0

def typedPass (p : Bool) : State → List Bool → List TMove
  | _, [] => []
  | s, b :: w =>
      (stationPiece p s b).map (translateMove (pitch w.length)) ++
        typedPass p (step s b).2 w

theorem pitch_eq_origin (side : Fin 4) (p : Tile.Construction.Prefix.Q6serGen.Parity) (k : Nat) :
    pitch k = (Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS side p).origin k := by
  funext a
  rw [Tile.Construction.Passes.Driver.Driver.origin_apply]
  fin_cases a <;> dsimp [pitch, Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS,
                      pos] <;> ring

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

theorem typedPass_map (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) (s : State) (w : List Bool) :
    ((Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS c.side p).passSchedule
      (simulator code hcode hseed) s w).map
        (Tile.Construction.Probe.ForwardChain.placedPlacement c v) =
    (typedPass (Tile.Construction.Prefix.ProbeTailDrivers.bitOf p) s w).map
      (Tile.Construction.Probe.ForwardChain.placedMove c v) := by
  induction w generalizing s with
  | nil => rfl
  | cons b w ih =>
    rw [Tile.Construction.Probe.ForwardChain.probe_pass_cons, List.map_append,
      Tile.Construction.Probe.ForwardChain.probe_station_eq, ih,
      typedPass, List.map_append, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a ha
    apply Prod.ext
    · change c.place (Position.translate
          (Position.translate v
            ((Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS c.side p).origin w.length))
                a.1) =
        c.place (Position.translate v (Position.translate (pitch w.length) a.1))
      rw [← pitch_eq_origin c.side p w.length]
      congr 1
      funext d
      simp only [Position.translate_apply]
      omega
    · rfl

def typedRow (c : ReceiverContext code) (row : Fin (c.height + 1)) : List TMove :=
  (typedPass (Tile.Construction.Prefix.ProbeTailDrivers.bitOf
      (Tile.Construction.Probe.RowFrame.rowParity row.val))
    .head (c.probeWord row.val)).map
      (translateMove (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds row.val))

def install (c : ReceiverContext code) (a : TMove) :
    Tile.Construction.Passes.Out.OutgoingSource.StringMove :=
  (c.place a.1, stile c.turn a.2)

theorem probeMoves_eq (c : ReceiverContext code) (row : Fin (c.height + 1)) :
    c.probeMoves hcode hseed row = (typedRow c row).map (install c) := by
  rw [context_probe_eq, typedPass_map]
  unfold typedRow
  rw [List.map_map]
  rfl

theorem probe_length (c : ReceiverContext code) (row : Fin (c.height + 1)) :
    (c.probeMoves hcode hseed row).length = (typedRow c row).length := by
  rw [probeMoves_eq, List.length_map]

def localAt (c : ReceiverContext code) (row : Fin (c.height + 1))
    (i : Fin (c.probeMoves hcode hseed row).length) : TMove :=
  (typedRow c row).get ⟨i.val, by rw [← probe_length (hcode := hcode) (hseed := hseed) c row]; exact
                                      i.isLt⟩

open Tile.Construction.Prefix.ProbeStore (tile2)

open Tile.Construction.FrameZero.ProbeTailRouteProbeChain (startL runL termL retA retB loL)

open Tile.Construction.Prefix.ProbeGuide (guidePiece)

def TwoFaces (t : PhysicalTile 3 Label) : Prop :=
  ∃ a b : Direction 3, ∀ d, t d ≠ none → d = a ∨ d = b

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end

end Tile.Construction.Probe.Registration


