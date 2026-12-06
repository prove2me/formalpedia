-- Prove2me | Definitions.hex_43.hex_fe.Def_Tile_Construction_Select_BF3eOut_part2
-- name    : Tile_Construction_Select_BF3eOut_part2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T00:53:12.868554+00:00
-- url     : https://prove2.me/theorems/43fe9176-45f6-43d7-90cb-376b336a6915
-- title:
--   Tile.Construction.Select.BF3eOut (part 2)
-- statement:
--   The OUT pass on the BF3e table (side `d = 3`, parity `e`).
--
--   Part 2 of the definition layer of module `Tile.Construction.Select.BF3eOut` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: definitions, structures, instances and definition-supporting lemmas of the module that the Theorem 1.3 nodes need and the earlier parts do not contain, verbatim and in source order. It imports the earlier parts its declarations use and declares none of their names. It imports the statement(s) of `Tile_Construction_Select_Select_BF3e_out_scanCheck`, `Tile_Construction_Select_Select_BF3e_out_headerCheck`, `Tile_Construction_Select_Select_BF3e_out_endCheck`, which must be Proved before it is published.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/BF3eOut.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Theorems.hex_9e.hex_2b.Thm_Tile_Construction_Select_Select_BF3e_out_scanCheck
import Theorems.hex_fa.hex_6b.Thm_Tile_Construction_Select_Select_BF3e_out_headerCheck
import Definitions.hex_14.hex_bd.Def_Tile_Construction_Select_BF3eInstance
import Theorems.hex_c5.hex_7e.Thm_Tile_Construction_Select_Select_BF3e_out_endCheck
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

namespace Tile.Construction.Select.Select.BF3e

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

/-- **The BF3e table is a certified OUT table** (winner side `3`). -/
def outTable : BFOutTable where
  base := table
  side := ⟨side, by decide⟩
  outStart := outStart
  keyBterm := keyBterm
  outCode := outCode
  out_scan := out_scanCheck
  out_end := out_endCheck
  out_header := out_headerCheck
  out_start := by decide +kernel
  live := by decide +kernel

end Tile.Construction.Select.Select.BF3e


