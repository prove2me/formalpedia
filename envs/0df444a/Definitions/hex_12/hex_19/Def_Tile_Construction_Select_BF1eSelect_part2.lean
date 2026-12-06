-- Prove2me | Definitions.hex_12.hex_19.Def_Tile_Construction_Select_BF1eSelect_part2
-- name    : Tile_Construction_Select_BF1eSelect_part2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T01:02:01.786925+00:00
-- url     : https://prove2.me/theorems/1219ee42-2a17-49c0-a41b-55ac40a6b040
-- title:
--   Tile.Construction.Select.BF1eSelect (part 2)
-- statement:
--   The SELECT pass on the BF1e table (side `d = 1`, parity `e`).
--
--   Part 2 of the definition layer of module `Tile.Construction.Select.BF1eSelect` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: definitions, structures, instances and definition-supporting lemmas of the module that the Theorem 1.3 nodes need and the earlier parts do not contain, verbatim and in source order. It imports the earlier parts its declarations use and declares none of their names. It imports the statement(s) of `Tile_Construction_Select_Select_BF1e_sel_scanCheck`, `Tile_Construction_Select_Select_BF1e_sel_headerCheck`, `Tile_Construction_Select_Select_BF1e_sel_endCheck`, which must be Proved before it is published.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/BF1eSelect.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Theorems.hex_36.hex_65.Thm_Tile_Construction_Select_Select_BF1e_sel_scanCheck
import Definitions.hex_54.hex_6e.Def_Tile_Construction_Select_BF1eInstance
import Theorems.hex_cd.hex_5c.Thm_Tile_Construction_Select_Select_BF1e_sel_headerCheck
import Theorems.hex_94.hex_9d.Thm_Tile_Construction_Select_Select_BF1e_sel_endCheck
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

namespace Tile.Construction.Select.Select.BF1e

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SelectionAutomaton (Act)

/-- **The BF1e table is a certified SELECT table.** -/
def selTable : BFSelectTable where
  base := table
  selStart := selStart
  selCode := selCodeS
  sel_scan := sel_scanCheck
  sel_end := sel_endCheck
  sel_header := sel_headerCheck
  sel_start := sel_start

end Tile.Construction.Select.Select.BF1e


