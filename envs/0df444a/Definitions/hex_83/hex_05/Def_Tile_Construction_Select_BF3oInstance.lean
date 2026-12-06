-- Prove2me | Definitions.hex_83.hex_05.Def_Tile_Construction_Select_BF3oInstance
-- name    : Tile_Construction_Select_BF3oInstance
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:12:27.137564+00:00
-- url     : https://prove2.me/theorems/8305d24b-2967-4ad7-a5f6-636b28922e85
-- title:
--   Tile.Construction.Select.BF3oInstance
-- statement:
--   The ALIGN/PACE phase on the BF3o table (side `d = 3`, parity `o`).
--
--   Definition layer of module `Tile.Construction.Select.BF3oInstance` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim. It imports the statement(s) of `Tile_Construction_Select_Select_BF3o_align_scanCheck`, `Tile_Construction_Select_Select_BF3o_pace_endCheck`, `Tile_Construction_Select_Select_BF3o_align_headerCheck`, `Tile_Construction_Select_Select_BF3o_pace_scanCheck`, `Tile_Construction_Select_Select_BF3o_align_endCheck`, `Tile_Construction_Select_Select_BF3o_data_wf` and others, which must be Proved before it is published.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/BF3oInstance.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_6d.hex_64.Def_Tile_Construction_Select_DiffStates
import Theorems.hex_a6.hex_a6.Thm_Tile_Construction_Select_Select_BF3o_align_scanCheck
import Theorems.hex_7f.hex_f5.Thm_Tile_Construction_Select_Select_BF3o_pace_endCheck
import Theorems.hex_68.hex_9a.Thm_Tile_Construction_Select_Select_BF3o_align_headerCheck
import Theorems.hex_9a.hex_0b.Thm_Tile_Construction_Select_Select_BF3o_pace_scanCheck
import Theorems.hex_66.hex_99.Thm_Tile_Construction_Select_Select_BF3o_align_endCheck
import Theorems.hex_d4.hex_8a.Thm_Tile_Construction_Select_Select_BF3o_data_wf
import Theorems.hex_c8.hex_e8.Thm_Tile_Construction_Select_Select_BF3o_pace_headerCheck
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

namespace Tile.Construction.Select.Select.BF3o

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

/-- The states from which the BF3o table can reach a row where it differs
from the `BF` table (the rows of states `428`, `961`, `2836`), those states included. -/
def diffStates : List ℕ := BFDiffStates.oddSides

/-- **The BF3o table is a certified BF table.** -/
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

end Tile.Construction.Select.Select.BF3o


