-- Prove2me | Definitions.hex_ed.hex_e8.Def_Tile_Construction_Prefix_Stitch
-- name    : Tile_Construction_Prefix_Stitch
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:28:31.448231+00:00
-- url     : https://prove2.me/theorems/ede88adb-17a1-4965-aa28-125aafec18c5
-- title:
--   Tile.Construction.Prefix.Stitch
-- statement:
--   Source-derived even reset and return splice.
--
--   Definition layer of module `Tile.Construction.Prefix.Stitch` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/Stitch.lean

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

namespace Tile.Construction.Prefix.Stitch

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Index

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Guide (polyline)

open Tile.Construction.Prefix.Return (xm xp ym yp zm zp)

set_option backward.isDefEq.respectTransparency false in
/-- Translation-independent phases of the working-reset generator. -/
inductive ResetPhase where
  | tail | lowerFirst | lowerMiddle | west | head
  deriving DecidableEq, Fintype

/-- Corners of the tail path (`c43_r1_restart_concrete.py`). -/
def tailCorners : List Pt := [(0,2,0), (0,2,5), (1,2,5), (1,8,5), (0,8,5)]

/-- Corners of the lower path of the first column. -/
def lowerFirstCorners : List Pt :=
  [(0,8,4), (0,9,4), (-1,9,4), (-1,9,9), (-1,18,9), (-1,18,1),
   (0,18,1), (1,18,1), (1,18,-1), (-1,18,-1), (-1,8,-1), (-1,8,5)]

/-- Corners of the lower path of a middle column. -/
def lowerMiddleCorners : List Pt :=
  [(0,8,4), (0,9,4), (-1,9,4), (-1,9,9), (-1,19,9), (-1,19,0),
   (0,19,0), (0,19,-1), (-1,19,-1), (-1,8,-1), (-1,8,5)]

/-- Corners of the head path, to its final launch cell. -/
def headCorners : List Pt :=
  [(0,8,6), (-2,8,6), (-2,8,11), (-2,24,11), (-2,24,4), (-2,25,4),
   (0,25,4), (2,25,4), (2,25,-1), (0,25,-1), (0,18,-1), (0,18,0)]

/-- Source geometry at x=y=0. The head omits its final launch cell,
as the splice replaces its predecessor's outgoing face by the return seam. -/
def points : ResetPhase → List Pt
  | .tail => (polyline tailCorners).dropLast
  | .lowerFirst => polyline lowerFirstCorners
  | .lowerMiddle => polyline lowerMiddleCorners
  | .west => (List.range 30).map fun k => (-((k + 2 : Nat) : Int),8,5)
  | .head => (polyline headCorners).dropLast

def resetEntry : String := "c43-r1-reset-start[e,Q6SER-complete]"

def returnEntry : String := "c43-r1-Q6SER-direct-return-even[from-head]"

def returnExit : String := "c43-r1-Q6SER-direct-return-even[to-q0]"

def namespaceReset (l : String) : String := "c43-r1-Q6SER-working-reset-even[" ++ l ++ "]"

def edgeStem : ResetPhase → String
  | .tail => "tail,e"
  | .lowerFirst => "lower,e,first"
  | .lowerMiddle => "lower,e,middle"
  | .west => "west,e"
  | .head => "head,e"

def edge (p : ResetPhase) (k : Nat) : String :=
  namespaceReset ("c43-r1-edge[" ++ edgeStem p ++ "," ++ toString k ++ "]")

def firstLabel : ResetPhase → String
  | .tail => resetEntry
  | .lowerFirst => namespaceReset "c43-r1-reset-lower[e,first]"
  | .lowerMiddle => namespaceReset "c43-r1-reset-lower[e,middle]"
  | .west => namespaceReset "c43-r1-reset-west-in[e]"
  | .head => namespaceReset "c43-r1-reset-upper[e]"

def finalLabel : ResetPhase → String
  | .tail => namespaceReset "c43-r1-reset-tail-fork[e]"
  | .lowerFirst | .lowerMiddle => namespaceReset "c43-r1-reset-west-in[e]"
  | .west => namespaceReset "c43-r1-reset-arrive[e]"
  | .head => returnEntry

def producer : ResetPhase → Pt
  | .tail => (0,1,0)
  | .lowerFirst | .lowerMiddle | .head => (0,8,5)
  | .west => (-1,8,5)

def finalDirection : ResetPhase → Direction 3
  | .tail | .lowerFirst | .lowerMiddle | .west => xm
  | .head => zm

/-- Source serial-path tile; internal labels record the source edge phase.
The last head tile uses the newly exposed downward return seam. -/
def resetTile (p : ResetPhase) (i : Fin (points p).length) : PhysicalTile 3 String :=
  let q := (points p)[i.val]
  let prev := if h : i.val = 0 then producer p
    else (points p)[i.val - 1]'(by omega)
  let il := if i.val = 0 then firstLabel p else edge p (i.val - 1)
  fun d =>
    if d = toward q prev then some il
    else if h : i.val + 1 < (points p).length then
      if d = toward q ((points p)[i.val + 1]'h) then some (edge p i.val) else none
    else if d = finalDirection p then some (finalLabel p) else none

/-- The two source reset forks share their upper port, with distinct
first/middle downward phases and distinct east incoming ports. -/
def resetFork (first : Bool) : PhysicalTile 3 String := fun d =>
  if d = xp then some (namespaceReset (if first then
    "c43-r1-reset-tail-fork[e]" else "c43-r1-reset-arrive[e]"))
  else if d = zm then some (firstLabel (if first then .lowerFirst else .lowerMiddle))
  else if d = zp then some (firstLabel .head) else none

/-- Source cap cell 14 has its old upward input removed and receives the
periodic return on +x. Its downward edge to retained cell 15 is unchanged. -/
def capReentry : PhysicalTile 3 String := fun d =>
  if d = xp then some returnExit
  else if d = zm then some "c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL,cap,14]]"
  else none

/-- Finite source roles for all new splice keys. -/
inductive StitchRole where
  | workingReset (phase : ResetPhase) (i : Fin (points phase).length)
  | resetFork (first : Bool)
  | periodicReturn (r : Tile.Construction.Prefix.Return.Role)
  | capReentry
  deriving DecidableEq

def roleEquiv : ((Sigma fun p : ResetPhase => Fin (points p).length) ⊕
    (Bool ⊕ (Tile.Construction.Prefix.Return.Role ⊕ Unit))) ≃ StitchRole :=
    { toFun := fun x => match x with
        | .inl ⟨p,i⟩ => .workingReset p i
        | .inr (.inl b) => .resetFork b
        | .inr (.inr (.inl r)) => .periodicReturn r
        | .inr (.inr (.inr _)) => .capReentry
      invFun := fun x => match x with
        | .workingReset p i => .inl ⟨p,i⟩
        | .resetFork b => .inr (.inl b)
        | .periodicReturn r => .inr (.inr (.inl r))
        | .capReentry => .inr (.inr (.inr ()))
      left_inv := by intro x; rcases x with ⟨p,i⟩ | (b | (r | u)) <;> simp
      right_inv := by intro x; cases x <;> rfl }

instance : Fintype StitchRole := Fintype.ofEquiv _ roleEquiv

/-- The source paths have 187 reset cells. This counts geometric phases,
not a list of frozen six-face keys. -/
theorem reset_path_lengths : ∀ p : ResetPhase, (points p).length =
    match p with
    | .tail => 13 | .lowerFirst => 47 | .lowerMiddle => 47 | .west => 30 | .head => 50 := by
  intro p; cases p <;> decide

def faces : StitchRole → PhysicalTile 3 String
  | .workingReset p i => resetTile p i
  | .resetFork b => resetFork b
  | .periodicReturn r => Tile.Construction.Prefix.Return.evenFaces r
  | .capReentry => capReentry

def recipe : Recipe String where
  RawIndex := StitchRole
  faces := faces

def family : Tile.Construction.Family.Family String := recipe.family

end Tile.Construction.Prefix.Stitch


