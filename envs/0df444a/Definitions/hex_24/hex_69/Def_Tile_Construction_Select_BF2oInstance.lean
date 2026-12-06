-- Prove2me | Definitions.hex_24.hex_69.Def_Tile_Construction_Select_BF2oInstance
-- name    : Tile_Construction_Select_BF2oInstance
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T23:53:13.989034+00:00
-- url     : https://prove2.me/theorems/2469f160-0ec2-418b-b101-c8fd1ae7d663
-- title:
--   Tile.Construction.Select.BF2oInstance
-- statement:
--   The ALIGN/PACE phase on the BF2o table (side `d = 2`, parity `o`).
--
--   Definition layer of module `Tile.Construction.Select.BF2oInstance` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim. It imports the statement(s) of `Tile_Construction_Select_Select_BF2o_pace_endCheck`, `Tile_Construction_Select_Select_BF2o_data_wf`, `Tile_Construction_Select_Select_BF2o_pace_scanCheck`, `Tile_Construction_Select_Select_BF2o_align_scanCheck`, `Tile_Construction_Select_Select_BF2o_align_endCheck`, which must be Proved before it is published.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/BF2oInstance.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_5e.hex_a0.Def_Tile_Construction_Select_Transfer
import Definitions.hex_c7.hex_bd.Def_Tile_Construction_Select_BF2oCertificate
import Theorems.hex_44.hex_92.Thm_Tile_Construction_Select_Select_BF2o_pace_endCheck
import Theorems.hex_62.hex_db.Thm_Tile_Construction_Select_Select_BF2o_data_wf
import Theorems.hex_5c.hex_22.Thm_Tile_Construction_Select_Select_BF2o_pace_scanCheck
import Theorems.hex_ca.hex_fc.Thm_Tile_Construction_Select_Select_BF2o_align_scanCheck
import Theorems.hex_8d.hex_44.Thm_Tile_Construction_Select_Select_BF2o_align_endCheck
import Definitions.hex_6d.hex_64.Def_Tile_Construction_Select_DiffStates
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

namespace Tile.Construction.Select.Select.BF2o

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

/-- The states from which the BF2o table can reach a row where it differs
from the `BF` table (the rows of states `428`), those states included. -/
def diffStates : List ℕ := BFDiffStates.sideTwo

/-- **The BF2o machine table agrees with the `BF` table outside `diffStates`.** -/
theorem tables_agree : Data.TablesAgree diffStates BF.data data :=
  Data.TablesAgree.of_check (by decide) (by decide +kernel)
    BF2o.keyTable_eq.symm
    (show [BF.keyALIGN, BF.keyFUP, BF.keyPACE, BF.keyBterm] =
      [BF2o.keyALIGN, BF2o.keyFUP, BF2o.keyPACE, BF2o.keyBterm] from rfl)

theorem align_headerCheck : data.headerScanCheckB (alignCodeOf alignCode) alignStart (ph0, aq0) = true :=
  tables_agree.headerScanCheckB (by decide) BFTable.bf0e.align_header

theorem pace_headerCheck : data.headerScanCheckB (paceCodeOf paceCode) paceStart (ph0, pq0) = true :=
  tables_agree.headerScanCheckB (by decide) BFTable.bf0e.pace_header

/-- **The BF2o table is a certified BF table.** -/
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

end Tile.Construction.Select.Select.BF2o


