-- Prove2me | Definitions.hex_44.hex_de.Def_Tile_Construction_Passes_Fup_Route_grp
-- name    : Tile_Construction_Passes_Fup_Route_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:35:47.677376+00:00
-- url     : https://prove2.me/theorems/44de7a9f-12a9-4883-9389-4b125e337220
-- title:
--   Passes.Fup.Route and 1 more modules
-- statement:
--   Definition layer of 2 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Passes.Fup.Fup`, `Tile.Construction.Passes.Fup.Route`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fup/Fup.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fup/Route.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_c3.hex_17.Def_Tile_Construction_Passes_Fup_RouteTables
import Aesop.Search.Queue
import Init.Core
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Bool
import Init.Data.Cast
import Init.Data.Char.Basic
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Int.Basic
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.Data.Repr
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.ToString.Basic
import Init.Data.Zero
import Init.GetElem
import Init.Prelude
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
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
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Data.String.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Antilipschitz
import Init.Classical
import Init.Control.Id
import Init.Data.Fin.Lemmas
import Init.Data.Function
import Init.Data.Int.DivMod.Basic
import Init.Data.List.Attach
import Init.Data.List.Perm
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Lemmas
import Init.Data.Option.Basic
import Init.Data.Ord.Basic
import Init.Data.String.Basic
import Init.Data.String.Bootstrap
import Init.Data.String.Decode
import Init.Data.String.Defs
import Init.Data.String.Extra
import Init.Data.String.FindPos
import Init.Data.String.Hashable
import Init.Data.String.Iter.Basic
import Init.Data.String.Iter.Intercalate
import Init.Data.String.Iterate
import Init.Data.String.Iterator
import Init.Data.String.Legacy
import Init.Data.String.Length
import Init.Data.String.Modify
import Init.Data.String.OrderInstances
import Init.Data.String.Pattern.Basic
import Init.Data.String.Pattern.Char
import Init.Data.String.Pattern.Pred
import Init.Data.String.Pattern.String
import Init.Data.String.PosRaw
import Init.Data.String.Search
import Init.Data.String.Slice
import Init.Data.String.Stream
import Init.Data.String.Subslice
import Init.Data.String.Substring
import Init.Data.String.TakeDrop
import Init.Data.String.Termination
import Init.Data.String.ToSlice
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.PropLemmas
import Init.WF
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Option
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Defs
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.SProd
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs
import Mathlib.Order.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Directed
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.PropInstances
import Mathlib.Order.RelIso.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Result

-- source: Tile.Construction.Passes.Fup.Fup
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Fup

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Driver

open Tile.Construction.Passes.Fup.PieceGenerated

/-- The read guard cell of bit `b`: the cell of the *other* bit's read tile,
occupied by an earlier pass. -/
def readGuardCell (b : Bool) : Cell := if b then (2, 0, 0) else (2, 2, 0)

/-- The exit guard cell: occupied at a nonfinal station on the reset cell, at
the final station on the next-LU cell. -/
def exitGuardCell (final : Bool) : Cell := if final then (31, 1, 1) else (31, 2, 0)

def readGuard (b : Bool) : Position 3 := cellPos (readGuardCell b)

def exitGuard (final : Bool) : Position 3 := cellPos (exitGuardCell final)

end Tile.Construction.Passes.Fup.Fup



end

-- source: Tile.Construction.Passes.Fup.Route
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Route

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Driver

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.Fup

open Tile.Construction.Passes.Fup.Tables

open Tile.Construction.Passes.Fup.RouteTables

/-- **The return segments of pass `FUP.(j+1)` at parity `p`**, as a pass
driver over the pass word (one segment per station; the symbols are not
read).  The east segment (state `true`) starts at the lower path `(31,8,4)`
under the prefix fork; each segment ends with its middle fork at `(-1,8,5)`,
which continues west (nonfinal, blocked by the station cell `(-1,8,6)`) or
starts the head (final, blocked by the head guard `(-1,8,4)`). -/
def routeDriver (j : Fin 9) (p : Bool) : Driver 3 Label where
  State := Bool
  step := fun _ _ => false
  shift := pos 32 0 0
  template := fun s _ => (segTable j p s).map decodeEntry
  first := fun s _ => decodeEntry (31, 8, 4, segRow j p s)
  exit := fun _ _ final => decodeEntry (segExit j p final)
  carried := fun _ _ final => {if final then pos (-1) 8 4 else pos (-1) 8 6}
  parent := fun _ _ _ => {pos 31 8 5}
  live := fun _ _ => true

end Tile.Construction.Passes.Fup.Route



end


