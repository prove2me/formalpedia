-- Prove2me | Definitions.hex_b8.hex_f2.Def_Tile_Construction_Prefix_StoreExit
-- name    : Tile_Construction_Prefix_StoreExit
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:32:42.752255+00:00
-- url     : https://prove2.me/theorems/b8f2c489-c3df-40c2-b383-ac7208cec621
-- title:
--   Tile.Construction.Prefix.StoreExit
-- statement:
--   The two actual continuations from the native odd store endpoint. Tail.
--
--   Definition layer of module `Tile.Construction.Prefix.StoreExit` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/StoreExit.lean

import Definitions.hex_f4.hex_3f.Def_Tile_Construction_Prefix_StoreSchedule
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

namespace Tile.Construction.Prefix.StoreExit

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide

open Tile.Construction.Prefix.ResetReceivers

open Tile.Construction.Prefix.StoreRoute Tile.Construction.Prefix.StoreSchedule

inductive ExitKind where
  | tail | direct
  deriving DecidableEq

def exitHasTail : ExitKind → Bool
  | .tail => true | .direct => false

def exitOut : ExitKind → Direction 3
  | .tail => zm | .direct => xp

def exitFace : ExitKind → Direction 3
  | .tail => zp | .direct => xm

def exitPort (s : State) (b : Bool) : ExitKind → Label
  | .tail => .doubleIn true s b
  | .direct => .north (.returnPath (transition true s b) 0)

theorem return_nonempty (w : Bool) : 0<(returnPoints true w).length := by
  cases w <;> decide

/-- The first actual double source role, retaining its native y coordinate. -/
def doubleStartCell (s : State) (b : Bool) : Position 3 × PhysicalTile 3 Label :=
  let q := doublePoint (sourceStoreY (step s b).1+1) 0
  (pos q.1 q.2.1 q.2.2,doubleTile true s b 0)

/-- The first actual return source role, after the north shift and native
patch. Its old xm input is present exactly on the no-tail branch. -/
def returnStartCell (s : State) (b : Bool) : Position 3 × PhysicalTile 3 Label :=
  let i : Fin (returnPoints true (step s b).1).length := ⟨0,return_nonempty (step s b).1⟩
  let pt := returnPoint true (step s b).1 i
  let q := northShift (sourceStoreY (step s b).1) (pos pt.1 pt.2.1 pt.2.2)
  (q,nativeReturnTile true s b q (shiftedReturnTile true s b i))

def exitCell (s : State) (b : Bool) : ExitKind → Position 3 × PhysicalTile 3 Label
  | .tail => doubleStartCell s b | .direct => returnStartCell s b

def exitKey : Label → Option (Parity × State × Bool × ExitKind)
  | .doubleIn p s b => some (p,s,b,.tail)
  | .north (.returnPath tr i) =>
      if i=0 then some (tr.parity,tr.current,tr.readBit,.direct) else none
  | _ => none

def NoExitInput (t : PhysicalTile 3 Label) : Prop :=
  ∀ k,(t (exitFace k)).bind exitKey=none

def ReturnOccurrence (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label) : Prop :=
  ∃ a ∈ shiftedReturnPiece true s b,(a.1,nativeReturnTile true s b a.1 a.2)=(q,t)

/-- All earlier source store cells are present before the native returnPort
moves. The final preceding terminal role is eastDrop. -/
def exitOccupied (b final w : Bool) : Finset (Position 3) :=
  insert (terminalPos w .eastDrop) (terminalOccupied b final w .returnPort)

end Tile.Construction.Prefix.StoreExit


