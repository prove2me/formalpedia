-- Prove2me | Definitions.hex_1b.hex_4b.Def_Tile_Construction_Select_BF0oInstance
-- name    : Tile_Construction_Select_BF0oInstance
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T22:04:58.866273+00:00
-- url     : https://prove2.me/theorems/1b4b1162-0ed6-4a93-b0ae-0c056c7e79be
-- title:
--   Tile.Construction.Select.BF0oInstance
-- statement:
--   The ALIGN/PACE phase on the BF0o table (side `d = 0`, parity `o`).
--
--   Definition layer of module `Tile.Construction.Select.BF0oInstance` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim. It imports the statement(s) of `Tile_Construction_Select_Select_BF0o_data_wf`, which must be Proved before it is published.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/BF0oInstance.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_1d.hex_e7.Def_Tile_Construction_Select_Table
import Definitions.hex_5e.hex_a0.Def_Tile_Construction_Select_Transfer
import Theorems.hex_d0.hex_24.Thm_Tile_Construction_Select_Select_BF0o_data_wf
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

/-- The BF0o machine table differs from the `BF` table nowhere. -/
def diffStates : List ℕ := []

/-- **The BF0o machine table agrees with the `BF` table outside `diffStates`.** -/
theorem tables_agree : Data.TablesAgree diffStates BF.data data :=
  Data.TablesAgree.of_eq (show BF.optTable = BF.optTable from rfl)
    (show BF.keyTable = BF.keyTable from rfl)
    (show [BF.keyALIGN, BF.keyFUP, BF.keyPACE, BF.keyBterm] =
      [BF0o.keyALIGN, BF0o.keyFUP, BF0o.keyPACE, BF0o.keyBterm] from rfl)

theorem align_out : (alignCodeOf alignCode).all (fun x => !diffStates.contains x.2) = true :=
  List.all_eq_true.mpr fun _ _ => by simp [diffStates]

/-- **The ALIGN symbol check** (the `BF` check, transferred). -/
theorem align_scanCheck :
    data.scanCheckB (gstep alignStep) (admG alignAdm) alignAlphabet (alignCodeOf alignCode) = true :=
  tables_agree.scanCheckB align_out BFTable.bf0e.align_scan

theorem align_endCheck :
    data.endScanCheckB (keyG alignKey) (kidOf keyALIGN keyPACE keyFUP) (alignCodeOf alignCode) = true :=
  tables_agree.endScanCheckB align_out BFTable.bf0e.align_end

theorem align_headerCheck : data.headerScanCheckB (alignCodeOf alignCode) alignStart (ph0, aq0) = true :=
  tables_agree.headerScanCheckB (by decide) BFTable.bf0e.align_header

theorem pace_out : (paceCodeOf paceCode).all (fun x => !diffStates.contains x.2) = true :=
  List.all_eq_true.mpr fun _ _ => by simp [diffStates]

/-- **The PACE symbol check** (the `BF` check, transferred). -/
theorem pace_scanCheck :
    data.scanCheckB (gstep paceStep) (admG paceAdm) paceAlphabet (paceCodeOf paceCode) = true :=
  tables_agree.scanCheckB pace_out BFTable.bf0e.pace_scan

theorem pace_endCheck :
    data.endScanCheckB (keyG paceKey) (kidOf keyALIGN keyPACE keyFUP) (paceCodeOf paceCode) = true :=
  tables_agree.endScanCheckB pace_out BFTable.bf0e.pace_end

theorem pace_headerCheck : data.headerScanCheckB (paceCodeOf paceCode) paceStart (ph0, pq0) = true :=
  tables_agree.headerScanCheckB (by decide) BFTable.bf0e.pace_header

/-- **The BF0o table is a certified BF table.** -/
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

end Tile.Construction.Select.Select.BF0o


