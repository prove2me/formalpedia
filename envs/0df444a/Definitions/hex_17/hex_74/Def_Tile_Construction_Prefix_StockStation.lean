-- Prove2me | Definitions.hex_17.hex_74.Def_Tile_Construction_Prefix_StockStation
-- name    : Tile_Construction_Prefix_StockStation
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:46:05.954366+00:00
-- url     : https://prove2.me/theorems/17743bbe-0a5c-4442-ad42-99a2a6710b35
-- title:
--   Tile.Construction.Prefix.StockStation
-- statement:
--   The Q6SER station rows of the stock, by rule.
--
--   Definition layer of module `Tile.Construction.Prefix.StockStation` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/StockStation.lean

import Definitions.hex_ed.hex_a1.Def_Tile_Construction_Prefix_Decrement_grp
import Definitions.hex_c4.hex_97.Def_Tile_Construction_Prefix_ReaderTriggerWord_grp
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

namespace Tile.Construction.Prefix.StockStation

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.StockStates

/-- A Q6SER station row: a source tile named by the parameters its labels mention. -/
inductive Row where
  | pre (s : State) (r : Fin 5)
  | branch (s : State) (b : Bool) (r : Fin 3)
  | store (s : State) (b : Bool) (i : Nat)
  | storeBridge (s : State) (b : Bool)
  | double (s : State) (b : Bool) (i : Fin 30)
  | ret (s : State) (b : Bool) (i : Nat)
  | retBridge (s : State) (b : Bool)
  | lo (t : State) (tail : Bool)
  | loTrig
  | marker (t : State) (i : Fin 90)
  | backwrite (i : Fin 534)
  | guide0 (t : State) (tail : Bool)
  | guide0Trig
  | guide (t : State) (i : Fin 62)
  | fork (t : State)
  deriving DecidableEq

def preRole (r : Fin 5) : Role :=
  if r.val = 0 then .lu else if r.val = 1 then .ln else if r.val = 2 then .pb
  else if r.val = 3 then .bl else .en

def branchRole (r : Fin 3) : Role :=
  if r.val = 0 then .branch else if r.val = 1 then .branchBack else .branchLow

/-- The state with the backwrite trigger (`isTrigger`: BODY prefix `00` reading `0`). -/
def triggerState : State := .body ⟨[false, false], by decide +kernel⟩

/-- The successor of the backwrite trigger. -/
def triggerNext : State := (step triggerState false).2

/-- The blank tile (no row has it; used outside the index ranges). -/
def blank : PhysicalTile 3 Label := fun _ => none

/-- The store-height shift of the transition. -/
def storeY (s : State) (b : Bool) : Int := sourceStoreY (step s b).1

def storeTile (s : State) (b : Bool) (i : Nat) : PhysicalTile 3 Label :=
  match (rawStorePiece true s b)[i]? with
  | some (q, t) => nativeStoreTile true s b (northShift (storeY s b) q)
                      (shiftedStoreTile true s b q t)
  | none => blank

def retTile (s : State) (b : Bool) (i : Nat) : PhysicalTile 3 Label :=
  if h : i < (Tile.Construction.Prefix.NativeReturn.returnPoints true (step s b).1).length then
    let q := Tile.Construction.Prefix.NativeReturn.returnPoint true (step s b).1 ⟨i, h⟩
    nativeReturnTile true s b (northShift (storeY s b) (pos q.1 q.2.1 q.2.2))
      (shiftedReturnTile true s b ⟨i, h⟩)
  else blank

/-- LO3 before the station patches: `lo t 0` in, `lo t 3` up. -/
def loRaw (t : State) : PhysicalTile 3 Label :=
  tile2 xm (.north (.lo true t 0)) zp (.north (.lo true t 3))

/-- `wrapNative` of LO3: wrapped by `downDown` at tail stations (`c = 1`). -/
def loOriginal (t : State) (c : Fin 3) : PhysicalTile 3 Label :=
  if c.val = 1 then fun e => (loRaw t e).map .downDown else loRaw t

/-- LO3 of the successor `t` in a station of class `c` (`nativeLoTile` at `pos 7 1 0`). -/
def loTile (t : State) (c : Fin 3) : PhysicalTile 3 Label := fun e =>
  if e = zp then none
  else if e = xp then (if c.val = 0 then some (.guide true t .entrance) else none)
  else if e = zm then
    (if c.val = 1 then some (.markIn true t) else if c.val = 2 then some .backwriteIn
     else loOriginal t c e)
  else loOriginal t c e

/-- The first guide tile of `t` in a station of class `c` (`firstGuideTile` at `pos 8 1 0`). -/
def guide0Tile (t : State) (c : Fin 3) : PhysicalTile 3 Label :=
  let g := Tile.Construction.Prefix.Guide.guideTile true t 0
  fun e =>
    if e = xm && c.val != 0 then none
    else if e = zm then
      (if c.val = 1 then some (.guide true t .entrance)
       else if c.val = 2 then some .backwriteResume else g e)
    else g e

/-- The decision fork of the successor `t` (`forkTile`). -/
def forkTileOf (t : State) : PhysicalTile 3 Label := fun e =>
  if e = xm then some (.guide true t .fork)
  else if e = zp then some (.north (.lo true t 3))
  else if e = yp then some (.resetStart true (resetKey t))
  else none

/-- **The tile of a row.** -/
def tile : Row → PhysicalTile 3 Label
  | .pre s r => readerTile true s false (preRole r)
  | .branch s b r => readerTile true s b (branchRole r)
  | .store s b i => storeTile s b i
  | .storeBridge s b => nativeStoreTile true s b (storeBridge true s b).1 (storeBridge true s b).2
  | .double s b i => doubleTile true s b i
  | .ret s b i => retTile s b i
  | .retBridge s b => nativeReturnTile true s b (returnBridge true s b).1 (returnBridge true s b).2
  | .lo t tail => loTile t (if tail then 1 else 0)
  | .loTrig => loTile triggerNext 2
  | .marker t i => markerTile true t i
  | .backwrite i => Tile.Construction.Prefix.Backwrite.backwriteTile i
  | .guide0 t tail => guide0Tile t (if tail then 1 else 0)
  | .guide0Trig => guide0Tile triggerNext 2
  | .guide t i => Tile.Construction.Prefix.Guide.guideTile true t ⟨i.val + 1, by omega⟩
  | .fork t => forkTileOf t

/-- The 894 transitions. -/
def transitions : List (State × Bool) := allStates.flatMap fun s => [(s, false), (s, true)]

end Tile.Construction.Prefix.StockStation


