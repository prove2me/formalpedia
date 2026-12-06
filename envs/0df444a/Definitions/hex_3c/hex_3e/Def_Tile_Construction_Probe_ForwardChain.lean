-- Prove2me | Definitions.hex_3c.hex_3e.Def_Tile_Construction_Probe_ForwardChain
-- name    : Tile_Construction_Probe_ForwardChain
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T10:35:02.351614+00:00
-- url     : https://prove2.me/theorems/3c3e8c5a-da7b-5206-a717-54861bb63b74
-- title:
--   Tile.Construction.Probe.ForwardChain
-- statement:
--   Forward bonds of the installed PROBE intake chronology.
--
--   Definition layer of module `Tile.Construction.Probe.ForwardChain` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Probe/ForwardChain.lean

import Definitions.hex_df.hex_da.Def_Tile_Construction_Prefix_Source
import Definitions.hex_52.hex_2a.Def_Tile_Construction_FrameZero_DropSourceInvariants_grp

set_option autoImplicit false

namespace Tile.Construction.Probe.ForwardChain

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Source

open Tile.Construction.Prefix.ProbeReader (Label physicalSpell labelSpell)

open Tile.Construction.Probe.StationChain (FLink NonTerm)

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.ProbeTailRoutePt (cp)

open Tile.Construction.Prefix.ProbeTailRouteProbeGeom

open Tile.Construction.Probe.TailRouteProbeDecoder

open Tile.Construction.FrameZero.ProbeTailRouteProbeChain

open Tile.Construction.Probe.StationChain

open Tile.Construction.Prefix.ProbeState (State step)

open Tile.Construction.Prefix.ProbeReader (Parity Label transition rawTile readerPiece readerPos)

open Tile.Construction.Prefix.ProbeStore (tile2 startTile startSecondTile bridgeStartTile northCornerTile northRunCount sourceStartY sourceStoreY storeX)

open Tile.Construction.Prefix.ProbeStationShift (storeBridge returnBridge)

open Tile.Construction.Prefix.ProbeNativeReturn (returnPoints evenReturnPoints oddReturnPoints)

open Tile.Construction.Prefix.ProbeGuide (guideTile guidePiece thisPoint incoming outgoing)

open Tile.Construction.Prefix.ProbeStation (forkTile stationPiece)

structure Span (xs : List TMove) (a z : TMove) : Prop where
  chain : List.IsChain FLink xs
  head : xs.head? = some a
  last : xs.getLast? = some z

def sa (p : Parity) (s : State) (b : Bool) : TMove :=
  (pos 0 (sourceStartY b) 0, startTile p s b)

def sc (p : Parity) (s : State) (b : Bool) : TMove :=
  (pos (storeX p) (sourceStartY b) 2, northCornerTile p s b)

def runMove (p : Parity) (s : State) (b : Bool) (i : Nat) : TMove :=
  (runP p b i, runNF (transition p s b) i)

def termFirst (p : Parity) (s : State) (b : Bool) : TMove :=
  (pos (storeX p) (sourceStoreY (step s b).1 + 1) 2,
    termNF (transition p s b))

def termLast (p : Parity) (s : State) (b : Bool) : TMove :=
  (pos 2 (sourceStoreY (step s b).1 + 1) 0,
    tile2 zp
      (if p then .north (.oddRepair (transition p s b) 4)
       else .north (.evenDrop (transition p s b) 1))
      xp (.north (.returnPath (transition p s b) 0)))

def loFirst (p : Parity) (s : State) (b : Bool) : TMove :=
  (pos (if p then 7 else 5) 1 0, loNF p (step s b).2 0)

def loLast (p : Parity) (s : State) (b : Bool) : TMove :=
  (pos 7 1 0, loNF p (step s b).2 (if p then 0 else 2))

def gm (p : Parity) (q : State) (i : Fin 63) : TMove :=
  (cp (thisPoint i), guideTile p q i)

theorem station_head (p : Parity) (s : State) (b : Bool) :
    (stationPiece p s b).head? = some (readerPos b .lu, rawTile p s b .lu) := by
  rw [station_eq]
  simp only [List.head?_append]
  rfl

/-- The final actual station choice, preserving its entered state and input bit. -/
def lastPair : State → Bool → List Bool → State × Bool
  | s, b, [] => (s, b)
  | s, b, b' :: w => lastPair (step s b).2 b' w

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

def placedMove (c : ReceiverContext code) (v : Position 3)
    (a : PhysicalMove 3 Label) : PhysicalMove 3 String :=
  (c.place (Position.translate v a.1), Tile.Construction.Prefix.ProbeTailDrivers.stationTileS c.side
      a.2)

def placedPlacement (c : ReceiverContext code) (v : Position 3)
    (a : (Tile.Construction.Tower.History.simulator code hcode hseed).Placement) :
        PhysicalMove 3 String :=
  (c.place (Position.translate v a.position), a.tile)

theorem probe_station_eq (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) (s : State) (b : Bool) (k : Nat) :
    ((Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS c.side p).stationSchedule
      (Tile.Construction.Tower.History.simulator code hcode hseed) s b k).map
          (placedPlacement c v) =
    (stationPiece (Tile.Construction.Prefix.ProbeTailDrivers.bitOf p) s b).map
      (placedMove c (Position.translate v ((Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS
          c.side p).origin k))) := by
  simp only [Tile.Construction.Passes.Driver.Driver.stationSchedule,
      Tile.Construction.Passes.Driver.Driver.placed, List.map_map]
  have ht : (Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS c.side p).template s b =
      (stationPiece (Tile.Construction.Prefix.ProbeTailDrivers.bitOf p) s b).map (fun a =>
        (a.1, Tile.Construction.Prefix.ProbeTailDrivers.stationTileS c.side a.2)) := by
    dsimp only [Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS]
  rw [ht, List.map_map]
  apply List.map_congr_left
  intro a ha
  apply Prod.ext
  · change c.place (Position.translate v (Position.translate _ a.1)) =
      c.place (Position.translate (Position.translate v _) a.1)
    congr 1
    simp only [Position.translate]
    abel
  · rfl

theorem probe_pass_cons (c : ReceiverContext code) (p : Tile.Construction.Prefix.Q6serGen.Parity)
    (s : State) (b : Bool) (w : List Bool) :
    (Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS c.side p).passSchedule
      (Tile.Construction.Tower.History.simulator code hcode hseed) s (b :: w) =
    (Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS c.side p).stationSchedule
      (Tile.Construction.Tower.History.simulator code hcode hseed) s b w.length ++
    (Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS c.side p).passSchedule
      (Tile.Construction.Tower.History.simulator code hcode hseed) (step s b).2 w :=
  (Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS c.side p).passSchedule_cons _ s b w

theorem placed_station_head (c : ReceiverContext code) (v : Position 3)
    (p : Parity) (s : State) (b : Bool) :
    ((stationPiece p s b).map (placedMove c v)).head? =
      some (placedMove c v (readerPos b .lu, rawTile p s b .lu)) := by
  rw [List.head?_map, station_head]
  rfl

theorem probe_pass_head (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) (s : State) (b : Bool) (w : List Bool) :
    (((Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS c.side p).passSchedule
      (Tile.Construction.Tower.History.simulator code hcode hseed) s (b :: w)).map
          (placedPlacement c v)).head? =
    some
        (placedMove c (Position.translate v ((Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS
        c.side p).origin w.length))
      (readerPos b .lu, rawTile (Tile.Construction.Prefix.ProbeTailDrivers.bitOf p) s b .lu)) := by
  rw [probe_pass_cons, List.map_append, probe_station_eq, List.head?_append,
    placed_station_head]
  rfl

end

end Tile.Construction.Probe.ForwardChain


