-- Prove2me | Definitions.hex_3a.hex_8a.Def_Tile_Construction_Select_BF2eSelect_part2
-- name    : Tile_Construction_Select_BF2eSelect_part2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:59:05.582126+00:00
-- url     : https://prove2.me/theorems/3a8afe92-c397-4183-9da5-2ca2367c031b
-- title:
--   Tile.Construction.Select.BF2eSelect (part 2)
-- statement:
--   The SELECT pass on the BF2e table (side `d = 2`, parity `e`).
--
--   Part 2 of the definition layer of module `Tile.Construction.Select.BF2eSelect` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: definitions, structures, instances and definition-supporting lemmas of the module that the Theorem 1.3 nodes need and the earlier parts do not contain, verbatim and in source order. It imports the earlier parts its declarations use and declares none of their names. It imports the statement(s) of `Tile_Construction_Select_Select_BF2e_sel_endCheck`, `Tile_Construction_Select_Select_BF2e_sel_scanCheck`, which must be Proved before it is published.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/BF2eSelect.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Theorems.hex_75.hex_d0.Thm_Tile_Construction_Select_Select_BF2e_sel_endCheck
import Theorems.hex_8e.hex_2a.Thm_Tile_Construction_Select_Select_BF2e_sel_scanCheck
import Init.Core
import Init.Data.List.Basic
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
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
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

namespace Tile.Construction.Select.Select.BF2e

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SelectionAutomaton (Act)

/-- **The BF2e table is a certified SELECT table.** -/
def selTable : BFSelectTable where
  base := table
  selStart := selStart
  selCode := selCodeS
  sel_scan := sel_scanCheck
  sel_end := sel_endCheck
  sel_header := sel_headerCheck
  sel_start := sel_start

end Tile.Construction.Select.Select.BF2e


