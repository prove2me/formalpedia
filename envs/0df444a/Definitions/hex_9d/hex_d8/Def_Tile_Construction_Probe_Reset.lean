-- Prove2me | Definitions.hex_9d.hex_d8.Def_Tile_Construction_Probe_Reset
-- name    : Tile_Construction_Probe_Reset
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T04:41:27.781955+00:00
-- url     : https://prove2.me/theorems/9dd8b053-b33c-41e5-bd1f-96f70434130c
-- title:
--   Tile.Construction.Probe.Reset
-- statement:
--   The PROBE6 row-to-row reset is physically forced.
--
--   Definition layer of module `Tile.Construction.Probe.Reset` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Probe/Reset.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_0a.hex_1c.Def_Tile_Construction_Probe_ResetData
import Definitions.hex_9c.hex_c0.Def_Tile_Construction_Chain_Chain
import Definitions.hex_a6.hex_ee.Def_Tile_Construction_Passes_Delay_TrvRouteExclusion_grp

set_option autoImplicit false

namespace Tile.Construction.Probe.Reset

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Chain.Chain

/-- **The column driver of the reset** at parity `p`: two control states (the
column under the last station, every other column), pitch `+32`, the column
pieces as templates.  A column starts at its lower path `(31, 8, 4)` from the
fork `(31, 8, 5)` (parent: the tail's fork or the previous middle fork) and
reads at its middle fork either the next station's guide `(-1, 8, 6)`
(nonfinal) or the head guard `(-1, 8, 4)` (final). -/
def returnDriver (p : Parity) : Driver 3 Label where
  State := Bool
  step := fun _ _ => false
  shift := cellPos (col 1)
  template := fun s _ => mv (colT p s)
  first := fun s _ => dec (colHead p s)
  exit := fun _ _ final => dec (colExit p final)
  carried := fun _ _ final => {cellPos (colGuard final)}
  parent := fun _ _ _ => {cellPos colFork}
  live := fun _ _ => true

/-- The column driver of a row of `n + 1` stations, placed so that its first
station (with `n` columns after it) sits at the last probe station: station
`k` at column `k - n`, i.e. probe station `n - k`. -/
def resetDriver (p : Parity) (n : ℕ) : Driver 3 Label :=
  (returnDriver p).offset (cellPos (col (-(n : ℤ))))

/-- The word the column driver reads: one symbol per station (the symbols are
not read by the templates). -/
def resetWord (n : ℕ) : List Bool := List.replicate (n + 1) false

/-- The moves of the tail (at the last station). -/
def tailMoves (p : Parity) : List (PhysicalMove 3 Label) := mv (resetTail p)

/-- The moves of the head path (at the first station, column `-n`). -/
def headMoves (p : Parity) (n : ℕ) : List (PhysicalMove 3 Label) :=
  mv (atL (col (-(n : ℤ))) (resetHead p))

/-- **The exit of the reset**: the next row's LU, at the first station. -/
def resetExit (p : Parity) (n : ℕ) : PhysicalMove 3 Label := dec (atE (col (-(n : ℤ))) (nextLu p))

/-- **The placements of the reset** of a row of `n + 1` stations: the tail,
the column pass (one column piece per station, east to west), the head path. -/
def resetSchedule (S : System 3 Label) (p : Parity) (n : ℕ) : List S.Placement :=
  (tailMoves p).map (Move.toPlacement S) ++
    (resetDriver p n).passSchedule S true (resetWord n) ++
    (headMoves p n).map (Move.toPlacement S)

end Tile.Construction.Probe.Reset


