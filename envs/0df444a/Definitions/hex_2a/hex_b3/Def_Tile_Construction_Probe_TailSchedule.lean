-- Prove2me | Definitions.hex_2a.hex_b3.Def_Tile_Construction_Probe_TailSchedule
-- name    : Tile_Construction_Probe_TailSchedule
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T06:49:36.674054+00:00
-- url     : https://prove2.me/theorems/2ab3f3d8-604f-46b3-baf0-da31d17035d4
-- title:
--   Tile.Construction.Probe.TailSchedule
-- statement:
--   The structural P5 schedule `p5T` and its cells (P5T, steps 2–3).
--
--   Definition layer of module `Tile.Construction.Probe.TailSchedule` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Probe/TailSchedule.lean

import Definitions.hex_bd.hex_26.Def_Tile_Construction_Prefix_ProbeTailDrivers

set_option autoImplicit false

namespace Tile.Construction.Probe.TailSchedule

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro Side)

open Tile.Construction.Passes.Driver

open Tile.Construction.Prefix.ProbeTailDrivers

open Tile.Construction.Model.Witness (R5CodeData)

noncomputable section

/-- One structural generation: the probe row of generation `k`, then its reset. -/
def roundScheduleS (S : System 3 String) (s : Fin 4) (n m : ℕ) (ds : List Bool) (k : ℕ) :
    List S.Placement :=
  (rowDriverS s n m ds k).passSchedule S Tile.Construction.Prefix.ProbeState.State.head
      (Tile.Construction.Probe.Word.probeWord (Tile.Construction.Probe.Word.rowWord ds k)) ++
    resetScheduleAtS S (Tile.Construction.Probe.RowFrame.rowOffset n m ds k) s
        (Tile.Construction.Probe.RowFrame.rowParity k)
      (Tile.Construction.Probe.RowFrame.probeTail ds k).length

/-- The structural chronology from chain entry to the entry of generation `k`. -/
def entryScheduleS (S : System 3 String) (s : Fin 4) (n m : ℕ) (ds : List Bool) :
    ℕ → List S.Placement
  | 0 => (walkMovesS s n m).map (Move.toPlacement S)
  | k + 1 => entryScheduleS S s n m ds k ++ roundScheduleS S s n m ds k

/-- **The complete structural P5 chronology**: chain, all continuing generations, the last
probe row; its final exit (the first apex tile) is not placed. -/
def completeScheduleS (S : System 3 String) (s : Fin 4) (n m : ℕ) (ds : List Bool) :
    List S.Placement :=
  entryScheduleS S s n m ds (Tile.Construction.Probe.Word.val ds) ++
    (rowDriverS s n m ds (Tile.Construction.Probe.Word.val ds)).passSchedule S
        Tile.Construction.Prefix.ProbeState.State.head
      (Tile.Construction.Probe.Word.probeWord (Tile.Construction.Probe.Word.rowWord ds
          (Tile.Construction.Probe.Word.val ds)))

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

end

end Tile.Construction.Probe.TailSchedule


