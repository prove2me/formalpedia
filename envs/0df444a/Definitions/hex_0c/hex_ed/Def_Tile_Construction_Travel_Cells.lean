-- Prove2me | Definitions.hex_0c.hex_ed.Def_Tile_Construction_Travel_Cells
-- name    : Tile_Construction_Travel_Cells
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:52:20.320267+00:00
-- url     : https://prove2.me/theorems/0ced5a90-98ef-4c68-8a4e-63864c0d636a
-- title:
--   Tile.Construction.Travel.Cells
-- statement:
--   The TRAVEL v2 passes by position only.
--
--   Definition layer of module `Tile.Construction.Travel.Cells` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Travel/Cells.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_b0.hex_15.Def_Tile_Construction_Travel_Word_grp
import Aesop.Search.Queue
import Batteries.Data.Fin.Lemmas
import Init.Core
import Init.Prelude
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Size
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Antilipschitz

set_option autoImplicit false

open Tile.Geometry

namespace Tile.Construction.Travel.Travel

/-- The generation parity of a pass (`trv.py` `pi = "e"`, `"o"`). -/
inductive Parity
  | even
  | odd
  deriving DecidableEq

/-- A bit as `0` or `1`. -/
def bnat (b : Bool) : ℕ := cond b 1 0

end Tile.Construction.Travel.Travel

namespace Tile.Construction.Travel.ChainTravelBox

/-- **The leg frame of a TRAVEL pass of `L` symbols**: the driver frame (last station at
the lattice origin, stations `32` apart towards `-x`) shifted by `32 (L - 1)` along `x`,
so that the first-read station's LU is at `(-1, 1, 1)`. -/
def legLocal (L : ℕ) (q : Position 3) : Tile.Construction.Model.Scale.Pt :=
    (q 0 + 32 * ((L : ℤ) - 1), q 1, q 2)

/-- The tight box of a pass of `L` symbols in the leg frame. -/
def TightBox (L : ℤ) (u : Tile.Construction.Model.Scale.Pt) : Prop :=
  -1 ≤ u.1 ∧ u.1 ≤ 32 * L - 1 ∧ -1 ≤ u.2.1 ∧ u.2.1 ≤ 20 ∧ 0 ≤ u.2.2 ∧ u.2.2 ≤ 7

end Tile.Construction.Travel.ChainTravelBox

namespace Tile.Construction.Travel.Cells

open Tile.Construction.Passes.Tdn.TDNPieceGenerated (Cell cellPos cellPos_zero cellPos_one cellPos_two)

open Tile.Construction.Passes.Tdn.TDNKGenerated

open Tile.Construction.Travel.Travel (Parity bnat)

open Tile.Geometry.Segments (polyline pieceBoxes covers_polyline InReg region_of_covers)

/-- **The cells of a TRAVEL station** of parity `p` reading `b` and writing `w`, station frame
(LU at `(-1, 1, 1)`, fork at `(31, 1, 0)`). -/
def stationCells (p b w : Bool) : List Cell := polyline (Rule.flatStationTurns p b w)

/-- The number of states of the TRAVEL v2 controller. -/
abbrev nStates : ℕ := 516

/-- The transition of the controller (`Tile.Construction.Travel.Travel.step`). -/
noncomputable def step (s : Fin nStates) (b : Bool) : Fin nStates :=
  ⟨Nat.mod (Tile.Construction.Travel.PackedTables.stepTab.get (Nat.add (Nat.mul 2 s.val) (bnat b)))
      nStates,
    Nat.mod_lt _ (by decide)⟩

/-- The bit the station of state `s` writes when it reads `b` (the Mealy output). -/
noncomputable def written (s : Fin nStates) (b : Bool) : Bool :=
  decide (Tile.Construction.Travel.PackedTables.outTab.get (2 * s.val + bnat b) ≠ 0)

/-- A station cell of the station with `k` symbols still to read (driver frame). -/
def stationAt (k : ℕ) (c : Cell) : Position 3 := cellPos (c.1 - 32 * (k : ℤ), c.2.1, c.2.2)

/-- **The position schedule of a TRAVEL pass** at parity `p` from state `s` over the row `w`:
the stations in reading order, each at its origin. -/
noncomputable def runCells (p : Bool) : Fin nStates → List Bool → List (Position 3)
  | _, [] => []
  | s, b :: w => (stationCells p b (written s b)).map (stationAt w.length) ++
      runCells p (step s b) w

end Tile.Construction.Travel.Cells


