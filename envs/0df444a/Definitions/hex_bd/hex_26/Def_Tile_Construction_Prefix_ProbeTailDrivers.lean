-- Prove2me | Definitions.hex_bd.hex_26.Def_Tile_Construction_Prefix_ProbeTailDrivers
-- name    : Tile_Construction_Prefix_ProbeTailDrivers
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T04:48:08.707171+00:00
-- url     : https://prove2.me/theorems/bd26a355-18b8-4cab-94e3-4488360bef6f
-- title:
--   Tile.Construction.Prefix.ProbeTailDrivers
-- statement:
--   The structural P5 drivers (P5T, step 2).
--
--   Definition layer of module `Tile.Construction.Prefix.ProbeTailDrivers` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/ProbeTailDrivers.lean

import Definitions.hex_02.hex_4c.Def_Tile_Construction_Reset_TailHead
import Definitions.hex_b4.hex_6d.Def_Tile_Construction_Intake_TailConcrete
import Definitions.hex_1e.hex_e7.Def_Tile_Construction_Passes_Lift_TypedDriver
import Definitions.hex_76.hex_04.Def_Tile_Construction_Reset_LowerFirst_grp
import Definitions.hex_79.hex_f7.Def_Tile_Construction_Probe_RowFrame
import Definitions.hex_9d.hex_d8.Def_Tile_Construction_Probe_Reset

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailDrivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver

open Tile.Construction.Chain.Chain (Entry Cell cellPos addCell col)

open Tile.Construction.Prefix.ProbeState (State)

noncomputable section

/-- The installed image, in the lane frame of side `s`, of a frame-zero source tile. -/
def renderS (s : Fin 4) (u : PhysicalTile 3 String) : PhysicalTile 3 String :=
  Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll
      (Tile.Construction.Frames.Frozen.tile (s + 2) u)

/-- The same on a move (position unchanged). -/
def renderMove (s : Fin 4) (m : PhysicalMove 3 String) : PhysicalMove 3 String :=
  (m.1, renderS s m.2)

/-- The PROBE parity bit (`even ↦ false`, `odd ↦ true`), as in the source grammar. -/
def bitOf : Q6serGen.Parity → Bool
  | .even => false
  | .odd => true

/-- An installed PROBE station tile: spelled, terminal fork repaired, framed. -/
def stationTileS (s : Fin 4) (t : PhysicalTile 3 Tile.Construction.Prefix.ProbeReader.Label) :
    PhysicalTile 3 String :=
  renderS s (Tile.Construction.FrameZero.Probe.repair
      (Tile.Construction.Prefix.ProbeReader.physicalSpell t))

/-- The LU reader tile of the station entered in `q`. -/
def luS (s : Fin 4) (p : Q6serGen.Parity) (q : State) : PhysicalTile 3 String :=
  stationTileS s (Tile.Construction.Prefix.ProbeReader.rawTile (bitOf p) q false .lu)

/-- A completed PROBE row: the countdown state is `done`. -/
def isDone : State → Bool
  | .done _ => true
  | _ => false

/-- The handoff tile after a row ending in `q`: the first reset tile for the continue key
(`done false`), the first apex tile for the terminal key (`done true`).  Other states never
end a row (`isDone`); there the next LU is used. -/
def handoffS (s : Fin 4) (p : Q6serGen.Parity) : State → PhysicalTile 3 String
  | .done false => renderS s (Tile.Construction.Reset.TailHead.tailSourceMove p 0).2
  | .done true => Tile.Construction.Intake.TailConcrete.apexTile s (bitOf p) 0
  | q => luS s p q

/-- **The structural PROBE6 row driver** of side `s` at parity `p`: states and transition of
`Tile.Construction.Prefix.ProbeState`, the station `stationPiece`, pitch `(-32, 0, 0)`. -/
def probeDriverS (s : Fin 4) (p : Q6serGen.Parity) : Driver 3 String where
  State := State
  step q b := (Tile.Construction.Prefix.ProbeState.step q b).2
  shift := pos (-32) 0 0
  template q b := (Tile.Construction.Prefix.ProbeStation.stationPiece (bitOf p) q b).map
    fun m => (m.1, stationTileS s m.2)
  first q _ := (pos (-1) 1 1, luS s p q)
  exit q b final :=
    if final then (pos 31 2 0, handoffS s p (Tile.Construction.Prefix.ProbeState.step q b).2)
    else (pos 31 1 1, luS s p (Tile.Construction.Prefix.ProbeState.step q b).2)
  carried _ b final := {Tile.Construction.Passes.Lift.TypedDriver.readGuard b,
                          Tile.Construction.Passes.Lift.TypedDriver.exitGuard final}
  parent _ _ _ := {pos (-1) 1 0}
  live q b := isDone (Tile.Construction.Prefix.ProbeState.step q b).2

/-- The structural row driver of generation `k` in the frame of the chain. -/
def rowDriverS (s : Fin 4) (n m : ℕ) (ds : List Bool) (k : ℕ) : Driver 3 String :=
  (probeDriverS s (Tile.Construction.Probe.RowFrame.rowParity k)).offset
      (Tile.Construction.Probe.RowFrame.rowOffset n m ds k)

/-- A column piece: the lower path (first column or middle column), the west chain, the
middle fork. -/
def colS (s : Fin 4) (p : Q6serGen.Parity) (first : Bool) : List (PhysicalMove 3 String) :=
  ((if first then (List.finRange 47).map (Tile.Construction.Reset.LowerFirst.sourceMove p)
    else (List.finRange 47).map (Tile.Construction.Reset.LowerMiddle.sourceMove p)) ++
    (List.finRange 30).map (Tile.Construction.Reset.West.sourceMove p) ++
    [Tile.Construction.Reset.TailHead.forkSourceMove p false]).map (renderMove s)

/-- The first move of a column piece. -/
def colFirstS (s : Fin 4) (p : Q6serGen.Parity) (first : Bool) : PhysicalMove 3 String :=
  renderMove s (if first then Tile.Construction.Reset.LowerFirst.sourceMove p 0
    else Tile.Construction.Reset.LowerMiddle.sourceMove p 0)

/-- The exit of a column piece: the next column's lower path one pitch west, or, after the
westmost column, the head path. -/
def colExitS (s : Fin 4) (p : Q6serGen.Parity) (final : Bool) : PhysicalMove 3 String :=
  if final then renderMove s (Tile.Construction.Reset.TailHead.headSourceMove p 0)
  else translateMove (cellPos (col (-1))) (colFirstS s p false)

/-- **The structural column driver** of the reset (two states: first / other columns). -/
def returnDriverS (s : Fin 4) (p : Q6serGen.Parity) : Driver 3 String where
  State := Bool
  step _ _ := false
  shift := cellPos (col 1)
  template q _ := colS s p q
  first q _ := colFirstS s p q
  exit _ _ final := colExitS s p final
  carried _ _ final := {cellPos (Tile.Construction.Probe.Reset.colGuard final)}
  parent _ _ _ := {cellPos Tile.Construction.Probe.Reset.colFork}
  live _ _ := true

/-- The column driver placed at the last probe station. -/
def resetDriverS (s : Fin 4) (p : Q6serGen.Parity) (n : ℕ) : Driver 3 String :=
  (returnDriverS s p).offset (cellPos (col (-(n : ℤ))))

/-- The continue tail (thirteen serial tiles and the first fork). -/
def tailMovesS (s : Fin 4) (p : Q6serGen.Parity) : List (PhysicalMove 3 String) :=
  ((List.finRange 13).map (Tile.Construction.Reset.TailHead.tailSourceMove p) ++
    [Tile.Construction.Reset.TailHead.forkSourceMove p true]).map (renderMove s)

/-- The head path at the first station (column `-n`). -/
def headMovesS (s : Fin 4) (p : Q6serGen.Parity) (n : ℕ) : List (PhysicalMove 3 String) :=
  ((List.finRange 51).map (Tile.Construction.Reset.TailHead.headSourceMove p)).map
    fun m => translateMove (cellPos (col (-(n : ℤ)))) (renderMove s m)

/-- **The structural reset** of a row of `n + 1` stations: tail, column pass, head path. -/
def resetScheduleS (S : System 3 String) (s : Fin 4) (p : Q6serGen.Parity) (n : ℕ) :
    List S.Placement :=
  (tailMovesS s p).map (Move.toPlacement S) ++
    (resetDriverS s p n).passSchedule S true (Tile.Construction.Probe.Reset.resetWord n) ++
    (headMovesS s p n).map (Move.toPlacement S)

/-- The structural reset translated to the origin of its row. -/
def resetScheduleAtS (S : System 3 String) (v : Position 3) (s : Fin 4)
    (p : Q6serGen.Parity) (r : ℕ) : List S.Placement :=
  (resetScheduleS S s p r).map (fun pl => ⟨Position.translate v pl.position, pl.tile⟩)

/-- One chain piece at column `x.2`: the legacy cell skeleton of kind `x.1`, carrying the
structural role tiles of that kind in order. -/
def pmS (s : Fin 4) (x : Q6serGen.CKind × ℤ) : List (PhysicalMove 3 String) :=
  List.zipWith (fun (c : Cell) r =>
      (cellPos (addCell (col x.2) c), renderS s (Tile.Construction.Passes.Lift.ChainStock.faces r)))
    ((Q6serGen.chainTmpl x.1).map Tile.Construction.Chain.Chain.Entry.cell)
    (Tile.Construction.Passes.Lift.ChainStock.roles x.1)

/-- The route of a list of chain pieces. -/
def routeS (s : Fin 4) : List (Q6serGen.CKind × ℤ) → List (PhysicalMove 3 String)
  | [] => []
  | x :: r => pmS s x ++ routeS s r

/-- **The structural chain** (exit excluded), with the piece list of
`Tile.Construction.Chain.Chain`. -/
def walkMovesS (s : Fin 4) (n m : ℕ) : List (PhysicalMove 3 String) :=
  routeS s ((.P, (n : ℤ) + 2) :: (.F, (n : ℤ) + 1) ::
    (Tile.Construction.Chain.Chain.mtail n ++ (Tile.Construction.Chain.Chain.qtail 2 n ++
        Tile.Construction.Chain.Chain.wtail n m)))

end

end Tile.Construction.Prefix.ProbeTailDrivers


