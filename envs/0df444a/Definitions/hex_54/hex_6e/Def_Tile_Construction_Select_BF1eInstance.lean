-- Prove2me | Definitions.hex_54.hex_6e.Def_Tile_Construction_Select_BF1eInstance
-- name    : Tile_Construction_Select_BF1eInstance
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T23:50:28.865442+00:00
-- url     : https://prove2.me/theorems/546e61fe-1132-4360-bd08-916162850a6e
-- title:
--   Tile.Construction.Select.BF1eInstance
-- statement:
--   The ALIGN/PACE phase on the BF1e table (side `d = 1`, parity `e`).
--
--   Definition layer of module `Tile.Construction.Select.BF1eInstance` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim. It imports the statement(s) of `Tile_Construction_Select_Select_BF1e_pace_endCheck`, `Tile_Construction_Select_Select_BF1e_pace_scanCheck`, `Tile_Construction_Select_Select_BF1e_align_headerCheck`, `Tile_Construction_Select_Select_BF1e_data_wf`, `Tile_Construction_Select_Select_BF1e_align_endCheck`, `Tile_Construction_Select_Select_BF1e_pace_headerCheck` and others, which must be Proved before it is published.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/BF1eInstance.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_6d.hex_64.Def_Tile_Construction_Select_DiffStates
import Theorems.hex_02.hex_86.Thm_Tile_Construction_Select_Select_BF1e_pace_endCheck
import Theorems.hex_42.hex_17.Thm_Tile_Construction_Select_Select_BF1e_pace_scanCheck
import Theorems.hex_0f.hex_9f.Thm_Tile_Construction_Select_Select_BF1e_align_headerCheck
import Theorems.hex_fa.hex_ee.Thm_Tile_Construction_Select_Select_BF1e_data_wf
import Theorems.hex_02.hex_b9.Thm_Tile_Construction_Select_Select_BF1e_align_endCheck
import Theorems.hex_fd.hex_fb.Thm_Tile_Construction_Select_Select_BF1e_pace_headerCheck
import Theorems.hex_21.hex_16.Thm_Tile_Construction_Select_Select_BF1e_align_scanCheck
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

/-- The states from which the BF1e table can reach a row where it differs
from the `BF` table (the rows of states `961`, `2836`), those states included. -/
def diffStates : List ℕ := BFDiffStates.oddSides

/-- **The BF1e table is a certified BF table.** -/
def table : BFTable where
  data := data
  wf := data_wf
  alignStart := alignStart
  paceStart := paceStart
  keyALIGN := keyALIGN
  keyPACE := keyPACE
  keyFUP := keyFUP
  guard := guardTile
  alignCode := alignCode
  paceCode := paceCode
  align_scan := align_scanCheck
  align_end := align_endCheck
  align_header := align_headerCheck
  align_start := by decide +kernel
  pace_scan := pace_scanCheck
  pace_end := pace_endCheck
  pace_header := pace_headerCheck
  pace_start := by decide +kernel
  live := by decide +kernel

end Tile.Construction.Select.Select.BF1e


