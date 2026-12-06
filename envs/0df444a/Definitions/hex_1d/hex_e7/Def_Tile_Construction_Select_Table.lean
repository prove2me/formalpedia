-- Prove2me | Definitions.hex_1d.hex_e7.Def_Tile_Construction_Select_Table
-- name    : Tile_Construction_Select_Table
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T21:54:53.748877+00:00
-- url     : https://prove2.me/theorems/1de745c5-c605-4e6b-9286-64aef5948659
-- title:
--   Tile.Construction.Select.Table
-- statement:
--   The ALIGN/PACE phase theorem for any certified BF table (P11/I2).
--
--   Definition layer of module `Tile.Construction.Select.Table` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim. It imports the statement(s) of `Tile_Construction_Select_Select_BF_pace_scanCheck`, `Tile_Construction_Select_Select_BF_data_wf`, `Tile_Construction_Select_Select_BF_align_scanCheck`, which must be Proved before it is published.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/Table.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Theorems.hex_fa.hex_f9.Thm_Tile_Construction_Select_Select_BF_pace_scanCheck
import Theorems.hex_c4.hex_fc.Thm_Tile_Construction_Select_Select_BF_data_wf
import Theorems.hex_dc.hex_d0.Thm_Tile_Construction_Select_Select_BF_align_scanCheck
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

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Passes.Out.CarriedWord

/-- The reset-key id of a word-level key with a receiver, for key ids
`a` (ALIGN), `p` (PACE), `f` (FUP, the physical key of PACE's `OUT`). -/
def kidOf (a p f : ℕ) : Key → Option ℕ
  | Key.ALIGN => some a
  | Key.PACE => some p
  | Key.OUT => some f
  | _ => none

/-- The generated ALIGN code list with `AState` keys. -/
def alignCodeOf (l : List ((ℕ × ℕ × Bool) × (ℕ × ℕ × Bool) × ℕ)) : List ((Ph × AState) × ℕ) :=
  l.map fun x => ((x.1, ⟨x.2.1.1, x.2.1.2.1, x.2.1.2.2⟩), x.2.2)

/-- The generated PACE code list with `PState` keys. -/
def paceCodeOf (l : List ((ℕ × ℕ × Bool) × (Bool × ℕ) × ℕ)) : List ((Ph × PState) × ℕ) :=
  l.map fun x => ((x.1, ⟨x.2.1.1, x.2.1.2⟩), x.2.2)

/-- **A certified BF table**: a symbolic driver stock that is well formed,
with ALIGN and PACE code tables that pass the symbol, end and header checks of
`Tile.Construction.Select.Scan` against the table, and whose three phase keys are live.
Every field is a closed kernel fact about generated data. -/
structure BFTable where
  /-- the generated station data -/
  data : Data
  /-- `Data.WF` of the data (the physical route certificate) -/
  wf : data.WF
  /-- ALIGN / PACE header states -/
  alignStart : ℕ
  paceStart : ℕ
  /-- reset-key ids of ALIGN, PACE, FUP -/
  keyALIGN : ℕ
  keyPACE : ℕ
  keyFUP : ℕ
  /-- the tile exposed for a key without receiver (never used by the theorems) -/
  guard : PTile
  /-- generated ALIGN / PACE code lists -/
  alignCode : List ((ℕ × ℕ × Bool) × (ℕ × ℕ × Bool) × ℕ)
  paceCode : List ((ℕ × ℕ × Bool) × (Bool × ℕ) × ℕ)
  align_scan : data.scanCheckB (gstep alignStep) (admG alignAdm) alignAlphabet
    (alignCodeOf alignCode) = true
  align_end : data.endScanCheckB (keyG alignKey) (kidOf keyALIGN keyPACE keyFUP)
    (alignCodeOf alignCode) = true
  align_header : data.headerScanCheckB (alignCodeOf alignCode) alignStart (ph0, aq0) = true
  align_start : alignStart < data.n
  pace_scan : data.scanCheckB (gstep paceStep) (admG paceAdm) paceAlphabet
    (paceCodeOf paceCode) = true
  pace_end : data.endScanCheckB (keyG paceKey) (kidOf keyALIGN keyPACE keyFUP)
    (paceCodeOf paceCode) = true
  pace_header : data.headerScanCheckB (paceCodeOf paceCode) paceStart (ph0, pq0) = true
  pace_start : paceStart < data.n
  live : keyALIGN ∈ data.liveKeys ∧ keyPACE ∈ data.liveKeys ∧ keyFUP ∈ data.liveKeys

namespace BFTable

variable (T : BFTable)

/-- The reset-key id of a word-level key with a receiver. -/
def kid : Key → Option ℕ := kidOf T.keyALIGN T.keyPACE T.keyFUP

/-- The ALIGN / PACE start states. -/
def alignS : Fin T.data.n := ⟨T.alignStart, T.align_start⟩

def paceS : Fin T.data.n := ⟨T.paceStart, T.pace_start⟩

/-- The keys along the ALIGN/PACE phase have receivers. -/
theorem kid_stageKey (j n i : ℕ) (_hi : i ≤ n + 1) :
    T.kid (stageKey j n i) =
      some (if i ≤ j then T.keyALIGN else if i ≤ n then T.keyPACE else T.keyFUP) := by
  unfold stageKey
  split_ifs <;> rfl

/-- The start state of the `i`-th post-SELECT pass: ALIGN for `i ≤ j`, PACE
after FOUND. -/
def phaseStart (j i : ℕ) : Fin T.data.n := if i ≤ j then T.alignS else T.paceS

/-- **`BF.data` (side `0`, parity `e`) is a certified BF table**, from the
checks already made in `Tile.Construction.Select.Certificate`, `Tile.Construction.Select.Align` and
`Tile.Construction.Passes.Pace`. -/
def bf0e : BFTable where
  data := BF.data
  wf := BF.data_wf
  alignStart := BF.alignStart
  paceStart := BF.paceStart
  keyALIGN := BF.keyALIGN
  keyPACE := BF.keyPACE
  keyFUP := BF.keyFUP
  guard := BF.guardTile
  alignCode := BF.alignCode
  paceCode := BF.paceCode
  align_scan := BF.align_scanCheck
  align_end := BF.align_endCheck
  align_header := BF.align_headerCheck
  align_start := BF.align_start
  pace_scan := BF.pace_scanCheck
  pace_end := BF.pace_endCheck
  pace_header := BF.pace_headerCheck
  pace_start := BF.pace_start
  live := ⟨BF.kid_live Key.ALIGN _ rfl, BF.kid_live Key.PACE _ rfl, BF.kid_live Key.OUT _ rfl⟩

end BFTable

end Tile.Construction.Select.Select


