-- Prove2me | Definitions.hex_16.hex_bf.Def_Tile_Construction_Passes_Lift_Lift1RouteShear
-- name    : Tile_Construction_Passes_Lift_Lift1RouteShear
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T21:49:31.300406+00:00
-- url     : https://prove2.me/theorems/16bf8344-ccd0-489a-9bd7-31f1ad1eaaee
-- title:
--   Tile.Construction.Passes.Lift.Lift1RouteShear
-- statement:
--   The LIFT_1 route blocks lie in the sheared segment boxes of their corners.
--
--   Definition layer of module `Tile.Construction.Passes.Lift.Lift1RouteShear` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Lift/Lift1RouteShear.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_47.hex_14.Def_Tile_Construction_Passes_Lift_Lift1RouteJBase
import Definitions.hex_97.hex_61.Def_Tile_Geometry_Shear
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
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
import Mathlib.Data.List.Chain
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Data.String.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1RouteJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (Parity Pt)

open Tile.Geometry.Segments (pieceBoxes Covers InBox)

open Tile.Geometry.Shear (shear shearBoxes)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerCorners lowerPoints headCorners headPoints)

open Tile.Construction.Passes.Lift.Lift1J (P3)

/-- The cell of a route move. -/
def cellR (m : MoveR) : Pt := P3 m.1

/-- The corners of the reset tail (`tailPoints 31 0 false`). -/
def tailCR : List Pt := [(31, 2, 0), (31, 2, 5), (32, 2, 5), (32, 8, 5)]

/-- The boxes of the reset tail and its fork, sheared. -/
def boxT : List (Pt × Pt) := shearBoxes (pieceBoxes tailCR ++ [((31, 8, 5), (31, 8, 5))])

/-- The boxes of the lower path, sheared. -/
def boxLo (first : Bool) : List (Pt × Pt) := shearBoxes (pieceBoxes (lowerCorners 31 0 first))

/-- The boxes of the head, sheared. -/
def boxH : List (Pt × Pt) := shearBoxes (pieceBoxes (headCorners (-1) 0))

/-- The boxes of the west chain and the middle fork (not sheared: below the cut). -/
def boxW : List (Pt × Pt) := [((29, 8, 5), (0, 8, 5))] ++ [((-1, 8, 5), (-1, 8, 5))]

/-- Cells of the tail block, of segment blocks, of the head and LU. -/
def cT : List Pt := eT.map EntR.c

def cS (f : Bool) : List Pt := (eLo f ++ eW).map EntR.c

def cH : List Pt := (eH ++ [luE]).map EntR.c

/-- Bounded facts about the five fixed blocks. -/
structure Geo : Prop where
  nT : cT.Nodup
  nS : ∀ f, (cS f).Nodup
  nH : cH.Nodup
  T : ∀ c ∈ cT, (31 ≤ c.1 ∧ c.1 ≤ 32 ∧ 2 ≤ c.2.1) ∧ c ∉ cS true ∧ c ≠ (31, 8, 6)
  S : ∀ f, ∀ c ∈ cS f, (-1 ≤ c.1 ∧ c.1 ≤ 32 ∧ (c.1 ≤ 0 → c.2 = (8, 5)) ∧
    (31 ≤ c.1 → c.2 ≠ (8, 5)) ∧ 8 ≤ c.2.1) ∧ c ≠ (31, 8, 6)
  H : ∀ c ∈ cH, (-3 ≤ c.1 ∧ c.1 ≤ 1 ∧ 8 ≤ c.2.1) ∧ (∀ f, c ∉ cS f) ∧ c ≠ (-1, 8, 4)

end Tile.Construction.Passes.Lift.Lift1RouteJ


