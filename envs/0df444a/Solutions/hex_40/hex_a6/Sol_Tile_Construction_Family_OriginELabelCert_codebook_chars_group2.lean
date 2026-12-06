-- Prove2me | solution 1 for Tile.Construction.Family.OriginELabelCert.codebook_chars_group2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-23T01:30:57.854303+00:00
-- url     : https://prove2.me/submissions/4583a9d5-febd-4bde-aa67-ed38a8a28335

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

theorem codebook_chars_raw48 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock48 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock48 := by decide +kernel

theorem codebook_chars_raw49 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock49 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock49 := by decide +kernel

theorem codebook_chars_raw50 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock50 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock50 := by decide +kernel

theorem codebook_chars_raw51 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock51 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock51 := by decide +kernel

theorem codebook_chars_raw52 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock52 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock52 := by decide +kernel

theorem codebook_chars_raw53 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock53 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock53 := by decide +kernel

theorem codebook_chars_raw54 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock54 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock54 := by decide +kernel

theorem codebook_chars_raw55 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock55 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock55 := by decide +kernel

theorem codebook_chars_raw56 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock56 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock56 := by decide +kernel

theorem codebook_chars_raw57 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock57 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock57 := by decide +kernel

theorem codebook_chars_raw58 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock58 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock58 := by decide +kernel

theorem codebook_chars_raw59 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock59 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock59 := by decide +kernel

theorem codebook_chars_raw60 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock60 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock60 := by decide +kernel

theorem codebook_chars_raw61 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock61 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock61 := by decide +kernel

theorem codebook_chars_raw62 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock62 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock62 := by decide +kernel

theorem codebook_chars_raw63 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock63 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock63 := by decide +kernel

theorem codebook_chars_raw64 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock64 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock64 := by decide +kernel

theorem codebook_chars_raw65 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock65 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock65 := by decide +kernel

theorem codebook_chars_raw66 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock66 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock66 := by decide +kernel

theorem codebook_chars_raw67 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock67 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock67 := by decide +kernel

theorem codebook_chars_raw68 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock68 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock68 := by decide +kernel

theorem codebook_chars_raw69 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock69 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock69 := by decide +kernel

theorem codebook_chars_raw70 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock70 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock70 := by decide +kernel

theorem codebook_chars_raw71 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock71 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock71 := by decide +kernel

theorem codebook_chars_group2_proof :
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock48 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock48) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock49 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock49) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock50 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock50) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock51 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock51) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock52 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock52) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock53 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock53) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock54 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock54) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock55 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock55) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock56 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock56) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock57 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock57) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock58 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock58) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock59 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock59) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock60 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock60) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock61 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock61) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock62 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock62) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock63 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock63) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock64 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock64) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock65 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock65) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock66 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock66) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock67 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock67) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock68 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock68) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock69 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock69) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock70 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock70) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock71 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock71) :=
  ⟨codebook_chars_raw48, codebook_chars_raw49, codebook_chars_raw50, codebook_chars_raw51, codebook_chars_raw52, codebook_chars_raw53, codebook_chars_raw54, codebook_chars_raw55, codebook_chars_raw56, codebook_chars_raw57, codebook_chars_raw58, codebook_chars_raw59, codebook_chars_raw60, codebook_chars_raw61, codebook_chars_raw62, codebook_chars_raw63, codebook_chars_raw64, codebook_chars_raw65, codebook_chars_raw66, codebook_chars_raw67, codebook_chars_raw68, codebook_chars_raw69, codebook_chars_raw70, codebook_chars_raw71⟩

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
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock48 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock48) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock49 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock49) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock50 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock50) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock51 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock51) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock52 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock52) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock53 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock53) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock54 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock54) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock55 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock55) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock56 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock56) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock57 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock57) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock58 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock58) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock59 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock59) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock60 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock60) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock61 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock61) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock62 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock62) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock63 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock63) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock64 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock64) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock65 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock65) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock66 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock66) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock67 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock67) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock68 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock68) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock69 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock69) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock70 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock70) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock71 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock71) :=
  @Tile.Construction.Family.OriginELabelCert.codebook_chars_group2_proof
end
