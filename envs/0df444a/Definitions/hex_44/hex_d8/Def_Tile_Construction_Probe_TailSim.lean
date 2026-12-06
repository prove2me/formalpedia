-- Prove2me | Definitions.hex_44.hex_d8.Def_Tile_Construction_Probe_TailSim
-- name    : Tile_Construction_Probe_TailSim
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:30:23.770199+00:00
-- url     : https://prove2.me/theorems/44d841cf-9dc2-4fd7-90fb-8f88ef782e74
-- title:
--   Tile.Construction.Probe.TailSim
-- statement:
--   Cell/control simulation of the numeric P5 drivers by the structural ones (P5T, step 3).
--
--   Definition layer of module `Tile.Construction.Probe.TailSim` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim. It imports the statement(s) of `Tile_Construction_Probe_TailSim_colHead_pos`, `Tile_Construction_Probe_TailSim_colS_pos`, `Tile_Construction_Probe_TailSim_colExit_pos`, which must be Proved before it is published.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Probe/TailSim.lean

import Definitions.hex_84.hex_61.Def_Tile_Construction_Prefix_ProbeTailCellSim
import Definitions.hex_61.hex_ba.Def_Tile_Construction_Passes_Delay_DepositRepairContacts_grp
import Theorems.hex_72.hex_97.Thm_Tile_Construction_Probe_TailSim_colHead_pos
import Theorems.hex_4f.hex_22.Thm_Tile_Construction_Probe_TailSim_colS_pos
import Theorems.hex_43.hex_8e.Thm_Tile_Construction_Probe_TailSim_colExit_pos

set_option autoImplicit false

namespace Tile.Construction.Probe.TailSim

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver

open Tile.Construction.Prefix.ProbeTailCellSim

open Tile.Construction.Prefix.ProbeTailDrivers

open Tile.Construction.Chain.Chain (Entry Cell cellPos addCell col dec mv atE atL)

open Tile.Construction.Prefix.Q6serGen (Parity PState pdelta pHead)

theorem bitOf_eq_sourceParity (p : Parity) : bitOf p =
    Tile.Construction.Probe.Lu.sourceParity p := by
  cases p <;> rfl

/-- The numeric handoff exists exactly at the `done` states of the translated state. -/
theorem pHead_isSome (p : Parity) (t : PState) :
    isDone (Tile.Construction.Passes.Lift.ProbeState.sourceState t) = (pHead p t).isSome := by
  cases p <;> cases t <;> rfl

/-- The station cells agree (`station_positions_eq`). -/
theorem probe_template_pos (s : Fin 4) (p : Parity) (q : PState) (b : Bool) :
    ((Tile.Construction.Prefix.ProbeStation.stationPiece (bitOf p)
        (Tile.Construction.Passes.Lift.ProbeState.sourceState q)
      b).map fun m => (m.1, stationTileS s m.2)).map Prod.fst =
        (Tile.Construction.Probe.Probe.localMoves p q b).map Prod.fst := by
  rw [Tile.Construction.Passes.Lift.ProbeStationGeometry.station_positions_eq, List.map_map,
    bitOf_eq_sourceParity]
  rfl

/-- Liveness agrees: the structural row ends exactly when the numeric handoff exists. -/
theorem probe_live (p : Parity) (q : PState) (b : Bool) :
    isDone
        (Tile.Construction.Prefix.ProbeState.step
        (Tile.Construction.Passes.Lift.ProbeState.sourceState q) b).2 =
      (pHead p (pdelta q b).2).isSome := by
  rw [← Tile.Construction.Passes.Lift.ProbeTransition.pdelta_next, pHead_isSome]

/-- **The structural PROBE driver simulates the numeric one cell for cell.** -/
def probeSim (s : Fin 4) (p : Parity) :
    DriverCellSim (Tile.Construction.Probe.Probe.probeDriver p) (probeDriverS s p) where
  state := Tile.Construction.Passes.Lift.ProbeState.sourceState
  step q b := Tile.Construction.Passes.Lift.ProbeTransition.pdelta_next q b
  shift := rfl
  template_pos q b := probe_template_pos s p q b
  first_pos _ _ := rfl
  exit_pos _ _ final := by cases final <;> rfl
  carried _ b final := by cases b <;> cases final <;> rfl
  parent _ _ _ := rfl
  live q b := probe_live p q b

/-- The row drivers of every generation. -/
def rowSim (s : Fin 4) (n m : ℕ) (ds : List Bool) (k : ℕ) :
    DriverCellSim (Tile.Construction.Probe.RowFrame.rowDriver n m ds k) (rowDriverS s n m ds k) :=
  (probeSim s (Tile.Construction.Probe.RowFrame.rowParity k)).offset
      (Tile.Construction.Probe.RowFrame.rowOffset n m ds k)

/-- **The structural column driver simulates the numeric one cell for cell.** -/
def returnSim (s : Fin 4) (p : Parity) :
    DriverCellSim (Tile.Construction.Probe.Reset.returnDriver p) (returnDriverS s p) where
  state := id
  step _ _ := rfl
  shift := rfl
  template_pos q _ := colS_pos s p q
  first_pos q _ := colHead_pos s p q
  exit_pos _ _ final := colExit_pos s p final
  carried _ _ _ := rfl
  parent _ _ _ := rfl
  live _ _ := rfl

def resetSim (s : Fin 4) (p : Parity) (n : ℕ) :
    DriverCellSim (Tile.Construction.Probe.Reset.resetDriver p n) (resetDriverS s p n) :=
  (returnSim s p).offset _

end Tile.Construction.Probe.TailSim


