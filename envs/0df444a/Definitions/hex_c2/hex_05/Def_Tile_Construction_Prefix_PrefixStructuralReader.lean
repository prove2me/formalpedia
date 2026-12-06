-- Prove2me | Definitions.hex_c2.hex_05.Def_Tile_Construction_Prefix_PrefixStructuralReader
-- name    : Tile_Construction_Prefix_PrefixStructuralReader
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:51:26.190201+00:00
-- url     : https://prove2.me/theorems/c2059c9a-79d1-4fad-832a-069baa0b78f9
-- title:
--   Tile.Construction.Prefix.PrefixStructuralReader
-- statement:
--   Source-native Q6SER reader piece.
--
--   Definition layer of module `Tile.Construction.Prefix.PrefixStructuralReader` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/PrefixStructuralReader.lean

import Definitions.hex_0f.hex_1a.Def_Tile_Construction_Prefix_Return_grp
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

namespace Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.Transition

abbrev Parity := Bool

structure Transition where
  parity : Parity
  current : State
  readBit : Bool
  writtenBit : Bool
  next : State
  deriving DecidableEq

def transition (p : Parity) (s : State) (b : Bool) : Transition :=
  ⟨p, s, b, (step s b).1, (step s b).2⟩

inductive StoreEdge where
  | saSa2 | saSb | sbSc
  deriving DecidableEq

inductive GuidePort where
  | entrance
  | edge (i : Fin 62)
  | fork
  deriving DecidableEq

inductive ResetKey where
  | complete
  | dormant (s : State)
  deriving DecidableEq

inductive NorthPort where
  | lo (p : Parity) (s : State) (level : Nat)
  | ln (p : Parity) (s : State) (edge : Fin 2)
  | bi (p : Parity) (s : State)
  | cp (p : Parity) (s : State)
  | branch (p : Parity) (s : State) (bit : Bool)
  | q (p : Parity) (s : State) (bit : Bool)
  | d (p : Parity) (s : State) (bit : Bool)
  | sa (p : Parity) (s : State) (bit : Bool)
  | store (tr : Transition) (edge : StoreEdge)
  | northPath (tr : Transition) (edge : Nat)
  | evenJog (tr : Transition) (edge : Fin 2)
  | evenDrop (tr : Transition) (edge : Fin 2)
  | oddRepair (tr : Transition) (edge : Nat)
  | returnPath (tr : Transition) (edge : Nat)
  | bridge (tr : Transition) (number : Fin 2) (outgoing : Bool)
  deriving DecidableEq

/-- `downDown` applies to the whole nonblank north label in a tail station;
it does not add an occurrence number or rename a blank face. -/
inductive Label where
  | north (port : NorthPort)
  | downDown (label : Label)
  | entryRoute
  | guide (p : Parity) (next : State) (port : GuidePort)
  | resetStart (p : Parity) (key : ResetKey)
  | doubleIn (p : Parity) (s : State) (b : Bool)
  | doubleOut (p : Parity) (s : State) (b : Bool)
  | doubleEdge (p : Parity) (s : State) (b : Bool) (i : Fin 29)
  | markIn (p : Parity) (next : State)
  | markEdge (p : Parity) (next : State) (i : Nat)
  | backwriteIn
  | backwriteEdge (i : Fin 533)
  | backwriteResume
  deriving DecidableEq

set_option backward.isDefEq.respectTransparency false in
inductive Role where
  | lu | ln | pb | bl | en | branch | branchBack | branchLow
  deriving DecidableEq, Fintype

def branchY (b : Bool) : Int := if b then 2 else 0

def readerPos (b : Bool) : Role → Position 3
  | .lu => pos (-1) 1 1
  | .ln => pos 0 1 1
  | .pb => pos 1 1 1
  | .bl => pos 1 1 0
  | .en => pos 2 1 0
  | .branch => pos 2 (branchY b) 0
  | .branchBack => pos 1 (branchY b) 0
  | .branchLow => pos 1 (if b then 3 else -1) 0

/-- Raw R1 reader faces before Q6 tail or entry patches. -/
def rawTile (p : Parity) (s : State) (b : Bool) : Role → PhysicalTile 3 Label
  | .lu => fun e =>
      if e = zm then some (.north (.lo p s 3))
      else if e = xp then some (.north (.ln p s 0)) else none
  | .ln => fun e =>
      if e = xm then some (.north (.ln p s 0))
      else if e = xp then some (.north (.ln p s 1)) else none
  | .pb => fun e =>
      if e = xm then some (.north (.ln p s 1))
      else if e = zm then some (.north (.bi p s)) else none
  | .bl => fun e =>
      if e = zp then some (.north (.bi p s))
      else if e = xp then some (.north (.cp p s)) else none
  | .en => fun e =>
      if e = xm then some (.north (.cp p s))
      else if e = ym then some (.north (.branch p s false))
      else if e = yp then some (.north (.branch p s true)) else none
  | .branch => fun e =>
      if e = (if b then ym else yp) then some (.north (.branch p s b))
      else if e = xm then some (.north (.q p s b)) else none
  | .branchBack => fun e =>
      if e = xp then some (.north (.q p s b))
      else if e = (if b then yp else ym) then some (.north (.d p s b)) else none
  | .branchLow => fun e =>
      if e = (if b then ym else yp) then some (.north (.d p s b))
      else if e = xm then some (.north (.sa p s b)) else none

def readerTile (p : Parity) (s : State) (b : Bool) (role : Role) :
    PhysicalTile 3 Label := fun e =>
  if !p && s == .head && role == .lu && e = zm then none
  else if !p && s == .head && role == .lu && e = xm then some .entryRoute
  else if hasTail s && !(role == .lu && e = zm) then
    (rawTile p s b role e).map .downDown
  else rawTile p s b role e

def readerPiece (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  ([.lu, .ln, .pb, .bl, .en, .branch, .branchBack, .branchLow] : List Role).map
    fun role => (readerPos b role, readerTile p s b role)

end Tile.Construction.Prefix.PrefixStructuralReader


