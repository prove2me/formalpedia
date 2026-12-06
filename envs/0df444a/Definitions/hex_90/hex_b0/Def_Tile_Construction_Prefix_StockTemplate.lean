-- Prove2me | Definitions.hex_90.hex_b0.Def_Tile_Construction_Prefix_StockTemplate
-- name    : Tile_Construction_Prefix_StockTemplate
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:37:07.200845+00:00
-- url     : https://prove2.me/theorems/90b02ee3-e531-46a2-8b5c-6aee131c63a3
-- title:
--   Tile.Construction.Prefix.StockTemplate
-- statement:
--   The Q6SER station templates, by rule.
--
--   Definition layer of module `Tile.Construction.Prefix.StockTemplate` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/StockTemplate.lean

import Definitions.hex_51.hex_c3.Def_Tile_Construction_Prefix_Stock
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

set_option autoImplicit false

namespace Tile.Construction.Prefix.StockTemplate

open Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.Store Tile.Construction.Prefix.StockStation

/-- The store rows in path order: `store s b i` for the `i`-th cell of `rawStorePiece`, the store
bridge inserted before the cell at `(storeX, storeY, 2)` (as `shiftedStorePiece` inserts it). -/
def storeRows (s : State) (b : Bool) : List Row :=
  let y := sourceStoreY (step s b).1
  ((rawStorePiece true s b).zipIdx).flatMap fun e =>
    if e.1.1 = pos (storeX true) y 2 then [.storeBridge s b, .store s b e.2] else [.store s b e.2]

/-- The return rows in path order: `ret s b i`, the return bridge after the cell where the path
crosses down (as `shiftedReturnPiece` inserts it). -/
def retRows (s : State) (b : Bool) : List Row :=
  let w := (step s b).1
  (List.finRange (Tile.Construction.Prefix.NativeReturn.returnPoints true w).length).flatMap
      fun i =>
    if Tile.Construction.Prefix.StationShift.crossesDown true w i then
        [.ret s b i.val, .retBridge s b]
    else [.ret s b i.val]

/-- The LO3 row of the successor `t` in a station of class `c`. -/
def loRow (t : State) (c : Nat) : Row := if c = 2 then .loTrig else .lo t (c == 1)

/-- The first guide row of the successor `t` in a station of class `c`. -/
def guide0Row (t : State) (c : Nat) : Row := if c = 2 then .guide0Trig else .guide0 t (c == 1)

/-- The rows of the template of `(s, b)` after its first six (the reader prefix LU LN PB BL EN and
the branch tile), in path order. -/
def tailRows (s : State) (b : Bool) : List Row :=
  let t := (step s b).2
  let c := stationClass s b
  [.branch s b 1, .branch s b 2] ++
    storeRows s b ++
    (if hasTail s then (List.finRange 30).map (.double s b) else []) ++
    retRows s b ++ [loRow t c] ++
    (if hasTail s then (List.finRange 90).map (.marker t) else []) ++
    (if isTrigger s b then (List.finRange 534).map .backwrite else []) ++
    [guide0Row t c] ++ (List.finRange 62).map (.guide t) ++ [.fork t]

/-- **The rows of the station template of `(s, b)`, in path order.** -/
def templateRows (s : State) (b : Bool) : List Row :=
  [.pre s 0, .pre s 1, .pre s 2, .pre s 3, .pre s 4, .branch s b 0] ++ tailRows s b

/-- The stock rows of the template of `(s, b)`, in the stock's rule numbering. -/
def templateIdx (s : State) (b : Bool) : List Nat :=
    (templateRows s b).map Tile.Construction.Prefix.Stock.q6Idx

end Tile.Construction.Prefix.StockTemplate


