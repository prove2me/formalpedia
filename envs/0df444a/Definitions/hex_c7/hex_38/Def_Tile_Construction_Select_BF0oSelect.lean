-- Prove2me | Definitions.hex_c7.hex_38.Def_Tile_Construction_Select_BF0oSelect
-- name    : Tile_Construction_Select_BF0oSelect
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:25:28.919816+00:00
-- url     : https://prove2.me/theorems/c73803c0-1571-4cbb-920d-34ca92df348d
-- title:
--   Tile.Construction.Select.BF0oSelect
-- statement:
--   The SELECT pass on the BF0o table (side `d = 0`, parity `o`).
--
--   Definition layer of module `Tile.Construction.Select.BF0oSelect` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/BF0oSelect.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_1b.hex_4b.Def_Tile_Construction_Select_BF0oInstance
import Definitions.hex_2f.hex_57.Def_Tile_Construction_Select_SelectTransfer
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

namespace Tile.Construction.Select.Select.BF0o

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SelectionAutomaton (Act)

/-- The SELECT code table with (phase, signature) keys. -/
def selCodeS : SelCode := selCode.map fun x => ((x.1, x.2.1), x.2.2)

theorem sel_out : selCodeS.all (fun x => !diffStates.contains x.2) = true :=
  Data.all_out_nil _

/-- **The SELECT symbol check** (the `BF` check, transferred). -/
theorem sel_scanCheck : data.selStepCheckB selCodeS = true :=
  tables_agree.selStepCheckB sel_out BF.selTable.sel_scan

theorem sel_endCheck : data.selEndCheckB selCodeS keyALIGN = true :=
  tables_agree.selEndCheckB sel_out BF.selTable.sel_end

theorem sel_headerCheck : data.selHeaderCheckB selCodeS selStart = true :=
  tables_agree.selHeaderCheckB (by decide) BF.selTable.sel_header

theorem sel_start : selStart < data.n := by decide +kernel

/-- **The BF0o table is a certified SELECT table.** -/
def selTable : BFSelectTable where
  base := table
  selStart := selStart
  selCode := selCodeS
  sel_scan := sel_scanCheck
  sel_end := sel_endCheck
  sel_header := sel_headerCheck
  sel_start := sel_start

end Tile.Construction.Select.Select.BF0o


