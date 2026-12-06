-- Prove2me | Definitions.hex_8f.hex_03.Def_Tile_Construction_Prefix_Tail
-- name    : Tile_Construction_Prefix_Tail
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:28:36.920604+00:00
-- url     : https://prove2.me/theorems/8f036713-fd70-46fa-9500-7a3a8244cdf4
-- title:
--   Tile.Construction.Prefix.Tail
-- statement:
--   Q6SER private tail routes.
--
--   Definition layer of module `Tile.Construction.Prefix.Tail` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/Tail.lean

import Definitions.hex_8d.hex_a1.Def_Tile_Construction_Prefix_ProbeGuide_grp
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

namespace Tile.Construction.Prefix.Tail

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Guide (polyline)

def doublePoints (y : Int) : List Pt :=
  ((List.range 14).map fun k => (2,y,-((k + 1 : Nat) : Int))) ++
  [(3,y,-14), (4,y,-14)] ++
  ((List.range 4).map fun k => (4,y,-((13 - k : Nat) : Int))) ++
  [(3,y,-10)] ++
  ((List.range 9).map fun k => (3,y,-((9 - k : Nat) : Int)))

theorem double_length (y : Int) : (doublePoints y).length = 30 := by
  simp [doublePoints]

def doublePoint (y : Int) (i : Fin 30) : Pt :=
  (doublePoints y)[i.val]'(by simpa [double_length] using i.isLt)

def doublePrev (y : Int) (i : Fin 30) : Pt :=
  if i.val = 0 then (2,y,0)
  else doublePoint y ⟨i.val - 1, by omega⟩

def doubleNext (y : Int) (i : Fin 30) : Pt :=
  if h : i.val + 1 < 30 then doublePoint y ⟨i.val + 1,h⟩ else (3,y,0)

def doubleIncoming (p : Parity) (s : State) (b : Bool) (i : Fin 30) : Label :=
  if i.val = 0 then .doubleIn p s b
  else .doubleEdge p s b ⟨i.val - 1, by omega⟩

def doubleOutgoing (p : Parity) (s : State) (b : Bool) (i : Fin 30) : Label :=
  if h : i.val + 1 < 30 then .doubleEdge p s b ⟨i.val, by omega⟩
  else .doubleOut p s b

def doubleTile (p : Parity) (s : State) (b : Bool) (i : Fin 30) :
    PhysicalTile 3 Label :=
  let y := sourceStoreY (step s b).1 + 1
  fun e =>
    if e = toward (doublePoint y i) (doublePrev y i) then
      some (doubleIncoming p s b i)
    else if e = toward (doublePoint y i) (doubleNext y i) then
      some (doubleOutgoing p s b i)
    else none

def doublePiece (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  let y := sourceStoreY (step s b).1 + 1
  (List.finRange 30).map fun i =>
    let q := doublePoint y i
    (pos q.1 q.2.1 q.2.2, doubleTile p s b i)

def markerPoints : List Pt := polyline
  [(7,1,-1), (7,1,-16), (-3,1,-16), (-3,18,-16),
   (-4,18,-16), (-4,0,-16), (8,0,-16), (8,0,-1), (8,1,-1)]

theorem marker_length : markerPoints.length = 90 := by decide

def markerPoint (i : Fin 90) : Pt :=
  markerPoints[i.val]'(by simpa [marker_length] using i.isLt)

def markerPrev (i : Fin 90) : Pt :=
  if i.val = 0 then (7,1,0)
  else markerPoint ⟨i.val - 1, by omega⟩

def markerNext (i : Fin 90) : Pt :=
  if h : i.val + 1 < 90 then markerPoint ⟨i.val + 1,h⟩ else (8,1,0)

def markerIncoming (p : Parity) (next : State) (i : Fin 90) : Label :=
  if i.val = 0 then .markIn p next
  else .markEdge p next (i.val - 1)

def markerOutgoing (p : Parity) (next : State) (i : Fin 90) : Label :=
  if i.val + 1 < 90 then .markEdge p next i.val else .guide p next .entrance

def markerTile (p : Parity) (next : State) (i : Fin 90) : PhysicalTile 3 Label :=
  fun e =>
    if e = toward (markerPoint i) (markerPrev i) then
      some (markerIncoming p next i)
    else if e = toward (markerPoint i) (markerNext i) then
      some (markerOutgoing p next i)
    else none

def markerPiece (p : Parity) (next : State) :
    List (Position 3 × PhysicalTile 3 Label) :=
  (List.finRange 90).map fun i =>
    let q := markerPoint i
    (pos q.1 q.2.1 q.2.2, markerTile p next i)

end Tile.Construction.Prefix.Tail


