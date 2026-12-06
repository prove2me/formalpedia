-- Prove2me | Definitions.hex_c2.hex_95.Def_Tile_Construction_Prefix_SealLN
-- name    : Tile_Construction_Prefix_SealLN
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:45:34.905837+00:00
-- url     : https://prove2.me/theorems/c295930d-be64-4ff9-8f58-27d282b44371
-- title:
--   Tile.Construction.Prefix.SealLN
-- statement:
--   Actual odd seal suffix and the Q6SER LN boundary.
--
--   Definition layer of module `Tile.Construction.Prefix.SealLN` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/SealLN.lean

import Definitions.hex_ed.hex_a1.Def_Tile_Construction_Prefix_Decrement_grp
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

namespace Tile.Construction.Prefix.SealLN

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Guide (polyline)

set_option backward.isDefEq.respectTransparency false in
inductive Phase where
  | cap | west | head
  deriving DecidableEq, Fintype

def phaseName : Phase → String
  | .cap => "cap" | .west => "west" | .head => "head"

/-- Exact source polyline points, before the cap suffix is selected. -/
def points : Phase → List Pt
  | .cap => polyline [(31,-15,14),(31,-15,-3),(32,-15,-3),(32,0,-3),
      (32,0,1),(32,1,1),(31,1,1),(31,0,1),(31,-1,1),(31,-1,-3),
      (-2,-1,-3),(-2,1,-3)]
  | .west => polyline [(-2,1,-1),(-2,2,-1),(-2,2,0),(-1,2,0),(-1,2,-2),
      (-3,2,-2),(-3,2,-3),(-34,2,-3),(-34,1,-3)]
  | .head => polyline [(-3,1,-2),(-3,0,-2),(-1,0,-2),(-1,0,0),(-1,1,0)]

inductive Port where
  | edge (phase : Phase) (i : Nat)
  | forkIn | continuePort | stopPort | originalReset | directReturn | launch
  deriving DecidableEq

def oddNamespace (s : String) : String := "c43-r1-Q6SEAL-odd[" ++ s ++ "]"

/-- The two external seams remain outside the odd seal namespace. -/
def spell : Port → String
  | .edge p i => oddNamespace ("c43-r1-edge[Q6SEAL," ++ phaseName p ++ "," ++ toString i ++ "]")
  | .forkIn => oddNamespace "c43-r1-Q6SEAL[fork-in]"
  | .continuePort => oddNamespace "c43-r1-Q6SEAL[continue]"
  | .stopPort => oddNamespace "c43-r1-Q6SEAL[stop]"
  | .originalReset => Tile.Construction.Prefix.WorkingReset.resetEntry
  | .directReturn => Tile.Construction.Prefix.WorkingReset.returnExit
  | .launch => Tile.Construction.Prefix.ProbeReader.labelSpell
      (.north (.lo false .head 3))

def producer : Phase → Pt
  | .cap => (31,-16,14)
  | .west | .head => (-2,1,-2)

def firstPort : Phase → Port
  | .cap => .originalReset | .west => .continuePort | .head => .stopPort

def finalPort : Phase → Port
  | .cap | .west => .forkIn | .head => .launch

/-- Source serial tile with outgoing/final assignment priority. -/
def serialTile (p : Phase) (i : Fin (points p).length) : PhysicalTile 3 Port :=
  let here := (points p)[i.val]
  let prev := if h : i.val = 0 then producer p else (points p)[i.val-1]'(by omega)
  let input := if i.val = 0 then firstPort p else .edge p (i.val-1)
  fun e =>
    if h : i.val+1 < (points p).length then
      if e = toward here ((points p)[i.val+1]'h) then some (.edge p i.val)
      else if e = toward here prev then some input else none
    else if e = zp then some (finalPort p)
    else if e = toward here prev then some input else none

/-- Only source indices at least14 are retained. -/
def capIndex (i : Fin ((points .cap).length - 14)) : Fin (points .cap).length :=
  ⟨i.val+14, by have := i.isLt; omega⟩

/-- The replay patches both faces of the first retained cap role. -/
def capTile (i : Fin ((points .cap).length - 14)) : PhysicalTile 3 Port := fun e =>
  if i.val = 0 ∧ e = zp then none
  else if i.val = 0 ∧ e = xp then some .directReturn
  else serialTile .cap (capIndex i) e

def forkTile : PhysicalTile 3 Port := fun e =>
  if e = zm then some .forkIn else if e = zp then some .continuePort
  else if e = xm then some .stopPort else none

/-- Semantic roles of the exact retained seal stock; no discarded cap prefix. -/
inductive Role where
  | cap (i : Fin ((points .cap).length - 14))
  | west (i : Fin (points .west).length)
  | head (i : Fin (points .head).length)
  | fork
  deriving DecidableEq, Fintype

opaque roleFintype : Fintype Role := inferInstance

def typedFaces : Role → PhysicalTile 3 Port
  | .cap i => capTile i
  | .west i => serialTile .west i
  | .head i => serialTile .head i
  | .fork => forkTile

def faces (r : Role) : PhysicalTile 3 String := fun e => (typedFaces r e).map spell

def recipe : Tile.Construction.Prefix.Index.Recipe String where
  RawIndex := Role
  finite := roleFintype
  faces := faces

def family : Tile.Construction.Family.Family String := recipe.family

end Tile.Construction.Prefix.SealLN


