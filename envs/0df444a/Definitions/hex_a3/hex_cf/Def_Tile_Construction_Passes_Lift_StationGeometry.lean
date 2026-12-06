-- Prove2me | Definitions.hex_a3.hex_cf.Def_Tile_Construction_Passes_Lift_StationGeometry
-- name    : Tile_Construction_Passes_Lift_StationGeometry
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:33:41.63207+00:00
-- url     : https://prove2.me/theorems/a3cfa897-c7fc-4300-b60f-8063d60da555
-- title:
--   Tile.Construction.Passes.Lift.StationGeometry
-- statement:
--   The cells of an odd Q6SER station, by rule.
--
--   Definition layer of module `Tile.Construction.Passes.Lift.StationGeometry` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Lift/StationGeometry.lean

import Definitions.hex_57.hex_97.Def_Tile_Construction_Prefix_StationShift
import Definitions.hex_c6.hex_7c.Def_Tile_Construction_Prefix_Backwrite
import Definitions.hex_8f.hex_03.Def_Tile_Construction_Prefix_Tail
import Init.Core
import Init.Data.Bool
import Init.Data.List.Basic
import Init.Data.List.Lemmas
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

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.SemanticGeometry

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide Tile.Construction.Prefix.Backwrite

def rawStore (b w : Bool) : List (Position 3) :=
  let y := sourceStoreY w
  let ys := sourceStartY b
  [pos 0 ys 0, pos (-1) ys 0, pos (-1) ys 1, pos (-1) ys 2] ++
    ((List.finRange (northRunCount b w)).map fun i =>
      pos (-1) (ys + 1 + (i.val : Int)) 2) ++
    [pos (-1) y 2, pos (-1) y 1, pos 0 y 1,
      pos 1 y 1, pos 2 y 1, pos 2 y 0]

def store (b w : Bool) : List (Position 3) :=
  let y := sourceStoreY w
  (rawStore b w).flatMap fun q =>
    if q = pos (-1) y 2 then [pos (-1) y 2, northShift y q]
    else [northShift y q]

def returning (w : Bool) : List (Position 3) :=
  let y := sourceStoreY w
  (List.finRange (returnPoints true w).length).flatMap fun i =>
    let q := returnPoint true w i
    let shifted := northShift y (pos q.1 q.2.1 q.2.2)
    if crossesDown true w i then [shifted, pos 5 y 3] else [shifted]

def double (w : Bool) : List (Position 3) :=
  (List.finRange 30).map fun i =>
    let q := doublePoint (sourceStoreY w + 1) i
    pos q.1 q.2.1 q.2.2

def marker : List (Position 3) :=
  (List.finRange 90).map fun i =>
    let q := markerPoint i
    pos q.1 q.2.1 q.2.2

def backwrite : List (Position 3) :=
  (List.finRange 534).map fun i =>
    let q := backwritePoint i
    pos q.1 q.2.1 q.2.2

def guide : List (Position 3) :=
  (List.finRange 63).map fun i =>
    let q := thisPoint i
    pos q.1 q.2.1 q.2.2

/-- Read bit, written bit, tail flag, trigger flag are the entire geometric
input. Semantic state identities affect only labels. -/
def positions (b w tail trigger : Bool) : List (Position 3) :=
  ([.lu, .ln, .pb, .bl, .en, .branch, .branchBack, .branchLow] : List Role).map
      (readerPos b) ++ store b w ++
    (if tail then double w else []) ++ returning w ++
    [northShift (sourceStoreY w) (pos 7 1 0)] ++
    (if tail then marker else []) ++ (if trigger then backwrite else []) ++
    guide ++ [pos 31 1 0]

/-- The cells after the common reader prefix: the two remaining branch cells and the station
path. -/
def suffix (b w tail trigger : Bool) : List (Position 3) :=
  [readerPos b .branchBack, readerPos b .branchLow] ++ store b w ++
    (if tail then double w else []) ++ returning w ++
    [northShift (sourceStoreY w) (pos 7 1 0)] ++
    (if tail then marker else []) ++ (if trigger then backwrite else []) ++
    guide ++ [pos 31 1 0]

end Tile.Construction.Passes.Lift.SemanticGeometry


