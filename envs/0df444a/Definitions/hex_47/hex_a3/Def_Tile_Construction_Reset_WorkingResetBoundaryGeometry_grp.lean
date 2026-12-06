-- Prove2me | Definitions.hex_47.hex_a3.Def_Tile_Construction_Reset_WorkingResetBoundaryGeometry_grp
-- name    : Tile_Construction_Reset_WorkingResetBoundaryGeometry_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:10:21.883832+00:00
-- url     : https://prove2.me/theorems/47a3ee96-f10b-428b-807b-4c476ef48309
-- title:
--   Reset.WorkingResetBoundaryGeometry and 5 more modules
-- statement:
--   Definition layer of 6 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Reset.WorkingResetBoundarySources`, `Tile.Construction.Reset.WorkingResetLabels`, `Tile.Construction.Reset.WorkingResetBoundaryLabels`, `Tile.Construction.Reset.SealDirectReturnSources`, `Tile.Construction.Reset.ProbeTailWorkingResetGeometryCompat`, `Tile.Construction.Reset.WorkingResetBoundaryGeometry`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Reset/WorkingResetBoundarySources.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Reset/WorkingResetLabels.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Reset/WorkingResetBoundaryLabels.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Reset/SealDirectReturnSources.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Reset/ProbeTailWorkingResetGeometryCompat.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Reset/WorkingResetBoundaryGeometry.lean

/- Actual first/last face geometry, with only five source-head Bool rows. -/

import Definitions.hex_c2.hex_95.Def_Tile_Construction_Prefix_SealLN
import Definitions.hex_f5.hex_dd.Def_Tile_Construction_Prefix_StockProbeLabels_grp
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Prelude
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Std.Data.String.ToNat

-- source: Tile.Construction.Reset.WorkingResetBoundarySources
section

set_option autoImplicit false

namespace Tile.Construction.Reset.WorkingResetFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Stitch (ResetPhase points reset_path_lengths)

open Tile.Construction.Prefix.WorkingReset

theorem points_pos (p : ResetPhase) : 0 < (points p).length := by
  rw [reset_path_lengths]
  cases p <;> decide

def firstIndex (p : ResetPhase) : Fin (points p).length := ⟨0, points_pos p⟩

def lastIndex (p : ResetPhase) : Fin (points p).length :=
  ⟨(points p).length - 1, by have := points_pos p; omega⟩

end Tile.Construction.Reset.WorkingResetFibres



end

-- source: Tile.Construction.Reset.WorkingResetLabels
section

set_option autoImplicit false

namespace Tile.Construction.Reset.WorkingResetFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Stitch (ResetPhase points)

open Tile.Construction.Prefix.WorkingReset

def coarseMark : ResetPhase → Char
  | .tail => 't'
  | .lowerFirst | .lowerMiddle => 'l'
  | .west => 'w'
  | .head => 'h'

end Tile.Construction.Reset.WorkingResetFibres



end

-- source: Tile.Construction.Reset.WorkingResetBoundaryLabels
section

set_option autoImplicit false

namespace Tile.Construction.Reset.WorkingResetFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Stitch (ResetPhase points)

open Tile.Construction.Prefix.WorkingReset

inductive Boundary where
  | entry | lowerFirst | lowerMiddle | westIn | upper | tailFork | arrive | returnEntry
  deriving DecidableEq

def boundaryLabel : Boundary → String
  | .entry => firstLabel .tail
  | .lowerFirst => firstLabel .lowerFirst
  | .lowerMiddle => firstLabel .lowerMiddle
  | .westIn => firstLabel .west
  | .upper => firstLabel .head
  | .tailFork => finalLabel .tail
  | .arrive => finalLabel .west
  | .returnEntry => finalLabel .head

def firstBoundary : ResetPhase → Boundary
  | .tail => .entry
  | .lowerFirst => .lowerFirst
  | .lowerMiddle => .lowerMiddle
  | .west => .westIn
  | .head => .upper

def finalBoundary : ResetPhase → Boundary
  | .tail => .tailFork
  | .lowerFirst | .lowerMiddle => .westIn
  | .west => .arrive
  | .head => .returnEntry

end Tile.Construction.Reset.WorkingResetFibres



end

-- source: Tile.Construction.Reset.SealDirectReturnSources
section

set_option autoImplicit false

namespace Tile.Construction.Reset.SealDirectReturn

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.SealLN

open Tile.Checker.TreeStock (xp zp)

/-- Small geometry guard only: the retained cap suffix has a first source role. -/
def capRetainedNonempty : Bool := decide (0 < (points .cap).length - 14)

theorem capRetainedNonempty_true : capRetainedNonempty = true := by decide

theorem cap_retained_nonempty : 0 < (points .cap).length - 14 :=
  of_decide_eq_true capRetainedNonempty_true

def capZero : Fin ((points .cap).length - 14) := ⟨0, cap_retained_nonempty⟩

end Tile.Construction.Reset.SealDirectReturn



end

-- source: Tile.Construction.Reset.ProbeTailWorkingResetGeometryCompat
section

set_option autoImplicit false

namespace Tile.Construction.Reset.WorkingResetGeometry

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.NativeReturn (toward)

open Tile.Construction.Prefix.Stitch (ResetPhase points)

open Tile.Construction.Prefix.WorkingReset

abbrev incomingDir := Tile.Construction.Prefix.ProbeTailWorkingResetGeometryDirections.incomingDir

abbrev outgoingDir := Tile.Construction.Prefix.ProbeTailWorkingResetGeometryDirections.outgoingDir

end Tile.Construction.Reset.WorkingResetGeometry



end

-- source: Tile.Construction.Reset.WorkingResetBoundaryGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Reset.WorkingResetFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Stitch (ResetPhase points)

open Tile.Construction.Prefix.WorkingReset

open Tile.Construction.Prefix.Return (xm xp ym yp zm zp)

open Tile.Construction.Reset.WorkingResetGeometry

def firstDirection : ResetPhase → Direction 3
  | .tail => ym
  | .lowerFirst | .lowerMiddle => zp
  | .west => xp
  | .head => zm

def firstDirectionCheck (p : ResetPhase) : Bool :=
  decide (incomingDir p (firstIndex p) = firstDirection p)

end Tile.Construction.Reset.WorkingResetFibres



end


