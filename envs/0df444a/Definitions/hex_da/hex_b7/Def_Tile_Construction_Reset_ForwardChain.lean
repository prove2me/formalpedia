-- Prove2me | Definitions.hex_da.hex_b7.Def_Tile_Construction_Reset_ForwardChain
-- name    : Tile_Construction_Reset_ForwardChain
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T11:08:55.361869+00:00
-- url     : https://prove2.me/theorems/dab7af15-d0ae-5e17-89e6-7f9522368686
-- title:
--   Tile.Construction.Reset.ForwardChain
-- statement:
--   Forward bonds of the structural PROBE reset.
--
--   Definition layer of module `Tile.Construction.Reset.ForwardChain` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Reset/ForwardChain.lean

import Definitions.hex_df.hex_da.Def_Tile_Construction_Prefix_Source

set_option autoImplicit false

namespace Tile.Construction.Reset.ForwardChain

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Source

open Tile.Construction.Tower.History

open Tile.Construction.Prefix.ProbeResetLN (Phase Port points serialTile)

open Tile.Construction.Probe.TailRouteReset (phaseMove outFace inFace inPort outPort)

open Tile.Construction.Prefix.ProbeTailRoutePt (cp)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- A typed reset parent and child have adjacent cells with equal facing ports. -/
def PortLink (a b : PhysicalMove 3 Port) : Prop :=
  ∃ e : Direction 3, nbr a.1 e = b.1 ∧
    ∃ g : Port, a.2 e = some g ∧ b.2 e.opposite = some g

def firstIndex (ph : Phase) : Fin (points ph).length :=
  ⟨0, Tile.Construction.Probe.TailRouteReset.phase_length_pos ph⟩

def lastIndex (ph : Phase) : Fin (points ph).length :=
  ⟨(points ph).length - 1, by have := Tile.Construction.Probe.TailRouteReset.phase_length_pos
                                  ph; omega⟩

def forkMove (p first : Bool) : PhysicalMove 3 Port :=
  (if first then Tile.Checker.TreeStock.pos 31 8 5 else Tile.Checker.TreeStock.pos (-1) 8 5,
    Tile.Construction.Prefix.ProbeResetLN.forkTile p first)

/-- Offset changes every placed position and preserves the driver chronology. -/
theorem offset_passSchedule {S : System 3 String} (D :
    Tile.Construction.Passes.Driver.Driver 3 String)
    (v : Position 3) (s : D.State) (w : List Bool) :
    (D.offset v).passSchedule S s w =
      (D.passSchedule S s w).map (fun a =>
        ({position := Position.translate v a.position, tile := a.tile} : S.Placement)) := by
  induction w generalizing s with
  | nil => rfl
  | cons b w ih =>
    simp only [Tile.Construction.Passes.Driver.Driver.passSchedule, List.map_append]
    change (D.offset v).stationSchedule S s b w.length ++
        (D.offset v).passSchedule S (D.step s b) w = _
    rw [ih]
    congr 1
    simp only [Tile.Construction.Passes.Driver.Driver.stationSchedule,
        Tile.Construction.Passes.Driver.Driver.offset_placed, List.map_map]
    apply List.map_congr_left
    intro a ha
    rfl

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

def installedMove (c : ReceiverContext code) (v : Position 3)
    (a : PhysicalMove 3 Port) : PhysicalMove 3 String :=
  (c.place (Position.translate v a.1),
    Tile.Construction.Prefix.ProbeTailDrivers.renderS c.side
        (GlueLift.liftTile Tile.Construction.Prefix.ProbeResetLN.spell a.2))

def placedSourceMove (c : ReceiverContext code) (v : Position 3)
    (a : PhysicalMove 3 String) : PhysicalMove 3 String :=
  (c.place (Position.translate v a.1), Tile.Construction.Prefix.ProbeTailDrivers.renderS c.side a.2)

def laneMove (c : ReceiverContext code) (v : Position 3) (a : PhysicalMove 3 String) :
    PhysicalMove 3 String := (c.place (Position.translate v a.1), a.2)

def lanePlacement (c : ReceiverContext code) (v : Position 3)
    (a : (simulator code hcode hseed).Placement) : PhysicalMove 3 String :=
  (c.place (Position.translate v a.position), a.tile)

def resetPass (c : ReceiverContext code) (v : Position 3)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) (n : Nat) :
    List (PhysicalMove 3 String) :=
  ((Tile.Construction.Prefix.ProbeTailDrivers.resetDriverS c.side p n).passSchedule
    (simulator code hcode hseed) true (Tile.Construction.Probe.Reset.resetWord n)).map
        (lanePlacement c v)

end

end Tile.Construction.Reset.ForwardChain

namespace Tile.Construction.Reset.ProbeResetSeams

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Source

open Tile.Construction.Prefix.ProbeTailDrivers

noncomputable section

variable {code : CanonicalTargetCode 2}
  {hcode : code.Valid} {hseed : code.seed.length = 1}

end

end Tile.Construction.Reset.ProbeResetSeams


