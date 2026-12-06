-- Prove2me | Definitions.hex_ff.hex_d1.Def_Tile_Construction_Passes_Delay_HeadGeometry
-- name    : Tile_Construction_Passes_Delay_HeadGeometry
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T23:22:51.560739+00:00
-- url     : https://prove2.me/theorems/ffd1e3b4-d56f-42aa-9534-2e63c733d846
-- title:
--   Tile.Construction.Passes.Delay.HeadGeometry
-- statement:
--   The fixed source head climbs to the next-generation reader. This indexed.
--
--   Definition layer of module `Tile.Construction.Passes.Delay.HeadGeometry` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/HeadGeometry.lean

import Definitions.hex_0c.hex_58.Def_Tile_Construction_Passes_Delay_StageGeometry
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

namespace Tile.Construction.Passes.Delay.HeadGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StageGeometry

def headPosition (i : Fin (headPoints (-1) 0).length) : Position 3 :=
  pointPosition (point (headPoints (-1) 0) i)

def headIncoming (i : Fin (headPoints (-1) 0).length) : Direction 3 :=
  Tile.Construction.Passes.Fan.StructuralGuide.toward (point (headPoints (-1) 0) i)
    (prior (headPoints (-1) 0) (-1,8,5) i)

def headOutgoing (i : Fin (headPoints (-1) 0).length) : Direction 3 :=
  if h : i.val+1 < (headPoints (-1) 0).length then
    Tile.Construction.Passes.Fan.StructuralGuide.toward (point (headPoints (-1) 0) i)
      (point (headPoints (-1) 0) ⟨i.val+1,h⟩)
  else zp

/-- The source corner list has 51 head cells. -/
theorem head_length : (headPoints (-1) 0).length = 51 := by decide

end Tile.Construction.Passes.Delay.HeadGeometry


