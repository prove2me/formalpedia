-- Prove2me | Definitions.hex_0c.hex_58.Def_Tile_Construction_Passes_Delay_StageGeometry
-- name    : Tile_Construction_Passes_Delay_StageGeometry
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T22:53:09.894224+00:00
-- url     : https://prove2.me/theorems/0c582164-768a-43f9-a6a9-ed5e33dd8c06
-- title:
--   Tile.Construction.Passes.Delay.StageGeometry
-- statement:
--   Source coordinate families for the DELAY stage.  The lists below project.
--
--   Definition layer of module `Tile.Construction.Passes.Delay.StageGeometry` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/StageGeometry.lean

import Definitions.hex_8c.hex_1a.Def_Tile_Construction_Passes_Delay_RouteForcing_grp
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Control

def DKey.phase : DKey → Nat
  | .idle ph | .deposit ph _ _ _ => ph
  | .dormant => 0

def DKey.first : DKey → Bool
  | .deposit _ _ first _ => first
  | _ => false

def DKey.final : DKey → Bool
  | .deposit _ _ _ final => final
  | _ => false

end Tile.Construction.Passes.Delay.Control

namespace Tile.Construction.Passes.Delay.StageGeometry

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.Positions

abbrev Pt := Tile.Construction.Passes.Fan.StructuralGuide.Pt

def pointPosition (q : Pt) : Position 3 := pos q.1 q.2.1 q.2.2

/-- The serial prefix positions, before adding the continuing reset fork. -/
def serialPrefixPositions (k : DKey) : List (Position 3) :=
  (List.finRange (prefixPoints 31 0 k).length).map fun i =>
    pointPosition (point (prefixPoints 31 0 k) i)

/-- Continuing keys produce the complete prefix including its fork. -/
def prefixGeom (k : DKey) : List (Position 3) :=
  if Tile.Construction.Passes.Delay.West.continuing k then
    serialPrefixPositions k ++ [pos 31 8 5]
  else []

/-- A final key's source serial path ends at the gate tile. -/
def zGeom (k : DKey) : List (Position 3) :=
  if k.final then serialPrefixPositions k else []

abbrev segGeomF := segmentPositions true

abbrev segGeomM := segmentPositions false

def headGeom : List (Position 3) :=
  (List.finRange (headPoints (-1) 0).length).map fun i =>
    pointPosition (point (headPoints (-1) 0) i)

/-- The same rectangle used by the stage far-offset separation proof. -/
def Bounded (ylo : Int) (cells : List (Position 3)) : Prop :=
  ∀ q ∈ cells, -3 ≤ q 0 ∧ q 0 ≤ 51 ∧ ylo ≤ q 1 ∧ q 1 ≤ 25

def swapXY (q : Pt) : Pt := (q.2.1,q.1,q.2.2)

end Tile.Construction.Passes.Delay.StageGeometry


