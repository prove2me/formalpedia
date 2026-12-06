-- Prove2me | Definitions.hex_84.hex_61.Def_Tile_Construction_Prefix_ProbeTailCellSim
-- name    : Tile_Construction_Prefix_ProbeTailCellSim
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T22:17:55.459297+00:00
-- url     : https://prove2.me/theorems/8461aae3-6ad1-4d1f-8468-14b134f3ac56
-- title:
--   Tile.Construction.Prefix.ProbeTailCellSim
-- statement:
--   Cell/control simulation between two pass drivers (P5T, step 3, generic part).
--
--   Definition layer of module `Tile.Construction.Prefix.ProbeTailCellSim` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/ProbeTailCellSim.lean

import Definitions.hex_a6.hex_ee.Def_Tile_Construction_Passes_Delay_TrvRouteExclusion_grp
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailCellSim

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Driver

variable {d : ℕ} {A B : Type*} [DecidableEq A] [DecidableEq B]

/-- **Cell/control simulation** of the driver `N` by the driver `S`: everything a pass
schedule, a cut or a window reads about positions and control agrees along the state map. -/
structure DriverCellSim (N : Driver d A) (S : Driver d B) where
  /-- The state map. -/
  state : N.State → S.State
  /-- The transitions commute with the state map. -/
  step : ∀ q b, state (N.step q b) = S.step (state q) b
  /-- Equal pitch. -/
  shift : S.shift = N.shift
  /-- Equal ordered template cells. -/
  template_pos : ∀ q b, (S.template (state q) b).map Prod.fst = (N.template q b).map Prod.fst
  /-- Equal launch cells. -/
  first_pos : ∀ q b, (S.first (state q) b).1 = (N.first q b).1
  /-- Equal exit cells. -/
  exit_pos : ∀ q b final, (S.exit (state q) b final).1 = (N.exit q b final).1
  /-- Equal carried blockers. -/
  carried : ∀ q b final, S.carried (state q) b final = N.carried q b final
  /-- Equal parent blockers. -/
  parent : ∀ q b final, S.parent (state q) b final = N.parent q b final
  /-- Equal liveness. -/
  live : ∀ q b, S.live (state q) b = N.live q b

namespace DriverCellSim

variable {N : Driver d A} {S : Driver d B} (C : DriverCellSim N S)

include C

/-- **A common translation preserves the simulation.** -/
def offset (v : Position d) : DriverCellSim (N.offset v) (S.offset v) where
  state := C.state
  step := C.step
  shift := C.shift
  template_pos q b := by
    have h := congrArg (List.map (Position.translate v)) (C.template_pos q b)
    simpa only [Driver.offset, List.map_map, Function.comp_def, translateMove] using h
  first_pos q b := congrArg (Position.translate v) (C.first_pos q b)
  exit_pos q b final := congrArg (Position.translate v) (C.exit_pos q b final)
  carried q b final := congrArg (Finset.image (Position.translate v)) (C.carried q b final)
  parent q b final := congrArg (Finset.image (Position.translate v)) (C.parent q b final)
  live := C.live

end DriverCellSim

end Tile.Construction.Prefix.ProbeTailCellSim


