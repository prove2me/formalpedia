-- Prove2me | Definitions.hex_c9.hex_2f.Def_Tile_Construction_Select_BF2eSelect
-- name    : Tile_Construction_Select_BF2eSelect
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:24:53.574032+00:00
-- url     : https://prove2.me/theorems/c92f831c-1d62-4002-ad8e-b1e69588ff47
-- title:
--   Tile.Construction.Select.BF2eSelect
-- statement:
--   The SELECT pass on the BF2e table (side `d = 2`, parity `e`).
--
--   Definition layer of module `Tile.Construction.Select.BF2eSelect` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/BF2eSelect.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_2f.hex_57.Def_Tile_Construction_Select_SelectTransfer
import Definitions.hex_2c.hex_1d.Def_Tile_Construction_Select_BF2eInstance
import Definitions.hex_c2.hex_03.Def_Tile_Construction_Select_PhysicalCarriedWord_part2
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

/-- The SELECT code table with (phase, signature) keys. -/
def selCodeS : SelCode := selCode.map fun x => ((x.1, x.2.1), x.2.2)

theorem sel_headerCheck : data.selHeaderCheckB selCodeS selStart = true :=
  tables_agree.selHeaderCheckB (by decide) BF.selTable.sel_header

theorem sel_start : selStart < data.n := by decide +kernel

end Tile.Construction.Select.Select.BF2e


