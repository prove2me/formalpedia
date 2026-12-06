-- Prove2me | solution 1 for Tile.Construction.Family.OriginELabelCert.codebook_chars_group5
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-23T01:40:31.046701+00:00
-- url     : https://prove2.me/submissions/8b55a40b-b183-41db-a0e7-0c7a9bd943d5

import Definitions.hex_8c.hex_af.Def_Tile_Construction_Family_OriginELabelCert
import Init.Data.String.Lemmas.StringOrder
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Definitions.hex_ed.hex_99.Def_Tile_Construction_Family_OriginELabelBase

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Family.OriginELabelCert
section

set_option autoImplicit false

namespace Tile.Construction.Family.OriginELabelCert

open Lean Elab Command Meta

open Tile.Checker.IndexTree

open Tile.Construction.Family.OriginELabelBase (labelAt)

open Tile.Construction.Family.OriginEProbeData (nativeLabelsTree)

variable {α β : Type}

theorem codebook_chars_raw120 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock120 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock120 := by decide +kernel

theorem codebook_chars_raw121 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock121 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock121 := by decide +kernel

theorem codebook_chars_raw122 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock122 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock122 := by decide +kernel

theorem codebook_chars_raw123 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock123 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock123 := by decide +kernel

theorem codebook_chars_raw124 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock124 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock124 := by decide +kernel

theorem codebook_chars_raw125 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock125 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock125 := by decide +kernel

theorem codebook_chars_raw126 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock126 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock126 := by decide +kernel

theorem codebook_chars_raw127 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock127 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock127 := by decide +kernel

theorem codebook_chars_raw128 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock128 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock128 := by decide +kernel

theorem codebook_chars_raw129 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock129 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock129 := by decide +kernel

theorem codebook_chars_raw130 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock130 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock130 := by decide +kernel

theorem codebook_chars_raw131 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock131 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock131 := by decide +kernel

theorem codebook_chars_raw132 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock132 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock132 := by decide +kernel

theorem codebook_chars_raw133 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock133 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock133 := by decide +kernel

theorem codebook_chars_raw134 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock134 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock134 := by decide +kernel

theorem codebook_chars_raw135 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock135 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock135 := by decide +kernel

theorem codebook_chars_raw136 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock136 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock136 := by decide +kernel

theorem codebook_chars_raw137 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock137 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock137 := by decide +kernel

theorem codebook_chars_raw138 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock138 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock138 := by decide +kernel

theorem codebook_chars_raw139 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock139 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock139 := by decide +kernel

theorem codebook_chars_raw140 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock140 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock140 := by decide +kernel

theorem codebook_chars_raw141 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock141 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock141 := by decide +kernel

theorem codebook_chars_raw142 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock142 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock142 := by decide +kernel

theorem codebook_chars_raw143 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock143 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock143 := by decide +kernel

theorem codebook_chars_group5_proof :
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock120 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock120) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock121 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock121) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock122 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock122) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock123 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock123) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock124 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock124) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock125 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock125) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock126 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock126) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock127 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock127) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock128 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock128) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock129 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock129) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock130 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock130) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock131 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock131) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock132 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock132) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock133 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock133) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock134 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock134) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock135 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock135) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock136 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock136) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock137 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock137) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock138 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock138) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock139 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock139) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock140 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock140) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock141 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock141) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock142 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock142) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock143 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock143) :=
  ⟨codebook_chars_raw120, codebook_chars_raw121, codebook_chars_raw122, codebook_chars_raw123, codebook_chars_raw124, codebook_chars_raw125, codebook_chars_raw126, codebook_chars_raw127, codebook_chars_raw128, codebook_chars_raw129, codebook_chars_raw130, codebook_chars_raw131, codebook_chars_raw132, codebook_chars_raw133, codebook_chars_raw134, codebook_chars_raw135, codebook_chars_raw136, codebook_chars_raw137, codebook_chars_raw138, codebook_chars_raw139, codebook_chars_raw140, codebook_chars_raw141, codebook_chars_raw142, codebook_chars_raw143⟩

end Tile.Construction.Family.OriginELabelCert



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Family in
open Tile.Construction.Family.OriginELabelCert in
open Lean in
open Elab in
open Command in
open Meta in
open Tile.Checker.IndexTree in
open Tile.Construction.Family.OriginELabelBase (labelAt) in
open Tile.Construction.Family.OriginEProbeData (nativeLabelsTree) in
theorem solution :
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock120 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock120) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock121 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock121) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock122 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock122) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock123 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock123) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock124 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock124) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock125 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock125) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock126 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock126) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock127 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock127) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock128 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock128) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock129 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock129) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock130 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock130) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock131 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock131) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock132 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock132) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock133 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock133) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock134 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock134) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock135 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock135) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock136 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock136) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock137 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock137) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock138 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock138) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock139 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock139) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock140 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock140) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock141 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock141) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock142 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock142) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock143 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock143) :=
  @Tile.Construction.Family.OriginELabelCert.codebook_chars_group5_proof
end
