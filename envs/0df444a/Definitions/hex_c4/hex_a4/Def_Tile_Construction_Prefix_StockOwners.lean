-- Prove2me | Definitions.hex_c4.hex_a4.Def_Tile_Construction_Prefix_StockOwners
-- name    : Tile_Construction_Prefix_StockOwners
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:53:29.069156+00:00
-- url     : https://prove2.me/theorems/c4a44e5c-52ae-4a44-afb7-1fa701c3b26c
-- title:
--   Tile.Construction.Prefix.StockOwners
-- statement:
--   Owners of a Q6SER station label, from the label's parameters.
--
--   Definition layer of module `Tile.Construction.Prefix.StockOwners` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/StockOwners.lean

import Definitions.hex_17.hex_74.Def_Tile_Construction_Prefix_StockStation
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

def storeLen (s : State) (b : Bool) : Nat := (rawStorePiece true s b).length

def retLen (s : State) (b : Bool) : Nat :=
  (Tile.Construction.Prefix.NativeReturn.returnPoints true (step s b).1).length

/-- The transitions into `t`. -/
def preds (t : State) : List (State × Bool) :=
  transitions.filter fun sb => (step sb.1 sb.2).2 == t

def storeRows (s : State) (b : Bool) : List Row :=
  .storeBridge s b :: (List.range (storeLen s b)).map (.store s b)

def retRows (s : State) (b : Bool) : List Row :=
  .retBridge s b :: (List.range (retLen s b)).map (.ret s b)

/-- The rows carrying the store bridge labels: the bridge tile and the store tiles at the two cells
around the cut (`shiftedStoreTile`). -/
def storeBridgeRows (s : State) (b : Bool) : List Row :=
  .storeBridge s b :: (List.range (storeLen s b)).filterMap fun i =>
    match (rawStorePiece true s b)[i]? with
    | some (q, _) =>
      if q = pos (storeX true) (sourceStoreY (step s b).1 - 1) 2 ∨
          q = pos (storeX true) (sourceStoreY (step s b).1) 2 then some (.store s b i) else none
    | none => none

/-- The rows carrying the return bridge labels: the bridge tile and the return tiles that cross the
cut (`shiftedReturnTile`). -/
def retBridgeRows (s : State) (b : Bool) : List Row :=
  .retBridge s b :: (List.range (retLen s b)).filterMap fun i =>
    if h : i < (Tile.Construction.Prefix.NativeReturn.returnPoints true (step s b).1).length then
      if crossesDown true (step s b).1 ⟨i, h⟩ || crossesIn true (step s b).1 ⟨i, h⟩ then
          some (.ret s b i)
      else none
    else none

def candNorth : NorthPort → List Row
  | .lo _ t _ => (List.finRange 5).map (.pre t) ++ [.fork t, .lo t false, .lo t true, .loTrig] ++
      (preds t).map fun sb => .ret sb.1 sb.2 (retLen sb.1 sb.2 - 1)
  | .ln _ s _ => (List.finRange 5).map (.pre s)
  | .bi _ s => (List.finRange 5).map (.pre s)
  | .cp _ s => (List.finRange 5).map (.pre s)
  | .branch _ s b => (List.finRange 5).map (.pre s) ++ (List.finRange 3).map (.branch s b)
  | .q _ s b => (List.finRange 3).map (.branch s b)
  | .d _ s b => (List.finRange 3).map (.branch s b)
  | .sa _ s b => (List.finRange 3).map (.branch s b) ++ [.store s b 0]
  | .store tr _ => (List.range 4).map (.store tr.current tr.readBit)
  | .northPath tr n => [.store tr.current tr.readBit (3 + n), .store tr.current tr.readBit (4 + n)]
  | .evenJog _ _ => []
  | .evenDrop _ _ => []
  | .oddRepair tr n =>
      let k := northRunCount tr.readBit (step tr.current tr.readBit).1
      [.store tr.current tr.readBit (4 + k + n), .store tr.current tr.readBit (5 + k + n)]
  | .returnPath tr n =>
      [.store tr.current tr.readBit (storeLen tr.current tr.readBit - 1),
       .ret tr.current tr.readBit n, .ret tr.current tr.readBit (n - 1)]
  | .bridge tr k _ =>
      if k.val = 0 then storeBridgeRows tr.current tr.readBit else
                          retBridgeRows tr.current tr.readBit

def candGuide (t : State) : GuidePort → List Row
  | .entrance => [.lo t false, .guide0 t false, .guide0 t true, .guide0Trig, .marker t 89]
  | .edge i =>
      (if i.val = 0 then [.guide0 t false, .guide0 t true, .guide0Trig]
       else [.guide t ⟨i.val - 1, by omega⟩]) ++ [.guide t ⟨i.val, by omega⟩]
  | .fork => [.guide t 61, .fork t]

def keyState : ResetKey → State
  | .complete => .done
  | .dormant s => s

/-- **Candidate owners of a label.** -/
def cand : Label → List Row
  | .north port => candNorth port
  | .downDown l => cand l
  | .entryRoute => []
  | .guide _ t port => candGuide t port
  | .resetStart _ key => [.fork (keyState key)]
  | .doubleIn _ s b => .double s b 0 :: storeRows s b
  | .doubleOut _ s b => .double s b 29 :: retRows s b
  | .doubleEdge _ s b i => [.double s b ⟨i.val, by omega⟩, .double s b ⟨i.val + 1, by omega⟩]
  | .markIn _ t => [.lo t true, .marker t 0]
  | .markEdge _ t i =>
      if h : i + 1 < 90 then [.marker t ⟨i, by omega⟩, .marker t ⟨i + 1, h⟩] else []
  | .backwriteIn => [.backwrite 0, .loTrig]
  | .backwriteEdge i => [.backwrite ⟨i.val, by omega⟩, .backwrite ⟨i.val + 1, by omega⟩]
  | .backwriteResume => [.backwrite 533, .guide0Trig]

def candNorthCore : NorthPort → List Row
  | .lo _ t _ => (List.finRange 5).map (.pre t) ++ [.fork t, .lo t false, .lo t true, .loTrig]
  | port => candNorth port

def predsNorth : NorthPort → List Row
  | .lo _ t _ => (preds t).map fun sb => .ret sb.1 sb.2 (retLen sb.1 sb.2 - 1)
  | _ => []

/-- The candidates of a label other than the predecessor return rows. -/
def candCore : Label → List Row
  | .north port => candNorthCore port
  | .downDown l => candCore l
  | l => cand l

/-- The predecessor return rows among the candidates of a label. -/
def predsPart : Label → List Row
  | .north port => predsNorth port
  | .downDown l => predsPart l
  | _ => []

end Tile.Construction.Prefix.StockStation


