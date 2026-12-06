-- Prove2me | Definitions.hex_2c.hex_1d.Def_Tile_Construction_Select_BF2eInstance
-- name    : Tile_Construction_Select_BF2eInstance
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T23:30:01.962574+00:00
-- url     : https://prove2.me/theorems/2c1dcd65-c188-42d1-acd3-2253989beb76
-- title:
--   Tile.Construction.Select.BF2eInstance
-- statement:
--   The ALIGN/PACE phase on the BF2e table (side `d = 2`, parity `e`).
--
--   Definition layer of module `Tile.Construction.Select.BF2eInstance` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim. It imports the statement(s) of `Tile_Construction_Select_Select_BF2e_align_endCheck`, `Tile_Construction_Select_Select_BF2e_data_wf`, `Tile_Construction_Select_Select_BF2e_pace_endCheck`, `Tile_Construction_Select_Select_BF2e_align_scanCheck`, `Tile_Construction_Select_Select_BF2e_pace_scanCheck`, which must be Proved before it is published.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/BF2eInstance.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_6d.hex_64.Def_Tile_Construction_Select_DiffStates
import Theorems.hex_64.hex_c9.Thm_Tile_Construction_Select_Select_BF2e_align_endCheck
import Theorems.hex_cd.hex_90.Thm_Tile_Construction_Select_Select_BF2e_data_wf
import Theorems.hex_50.hex_55.Thm_Tile_Construction_Select_Select_BF2e_pace_endCheck
import Theorems.hex_3f.hex_ed.Thm_Tile_Construction_Select_Select_BF2e_align_scanCheck
import Theorems.hex_de.hex_21.Thm_Tile_Construction_Select_Select_BF2e_pace_scanCheck
import Definitions.hex_5e.hex_a0.Def_Tile_Construction_Select_Transfer
import Definitions.hex_62.hex_ff.Def_Tile_Construction_Select_BF2eCertificate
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

/-- The states from which the BF2e table can reach a row where it differs
from the `BF` table (the rows of states `428`), those states included. -/
def diffStates : List ℕ := BFDiffStates.sideTwo

/-- **The BF2e machine table agrees with the `BF` table outside `diffStates`.** -/
theorem tables_agree : Data.TablesAgree diffStates BF.data data :=
  Data.TablesAgree.of_check (by decide) (by decide +kernel)
    BF2e.keyTable_eq.symm
    (show [BF.keyALIGN, BF.keyFUP, BF.keyPACE, BF.keyBterm] =
      [BF2e.keyALIGN, BF2e.keyFUP, BF2e.keyPACE, BF2e.keyBterm] from rfl)

theorem align_headerCheck : data.headerScanCheckB (alignCodeOf alignCode) alignStart (ph0, aq0) = true :=
  tables_agree.headerScanCheckB (by decide) BFTable.bf0e.align_header

theorem pace_headerCheck : data.headerScanCheckB (paceCodeOf paceCode) paceStart (ph0, pq0) = true :=
  tables_agree.headerScanCheckB (by decide) BFTable.bf0e.pace_header

/-- **The BF2e table is a certified BF table.** -/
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

end Tile.Construction.Select.Select.BF2e


