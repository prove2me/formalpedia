-- Prove2me | solution 1 for Tile.Construction.Family.OriginELabelCert.codebook_chars_group3
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-23T01:40:27.726803+00:00
-- url     : https://prove2.me/submissions/da48f36d-ad5e-4fd0-9cc3-6512d824bfa8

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

theorem codebook_chars_raw72 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock72 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock72 := by decide +kernel

theorem codebook_chars_raw73 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock73 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock73 := by decide +kernel

theorem codebook_chars_raw74 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock74 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock74 := by decide +kernel

theorem codebook_chars_raw75 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock75 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock75 := by decide +kernel

theorem codebook_chars_raw76 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock76 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock76 := by decide +kernel

theorem codebook_chars_raw77 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock77 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock77 := by decide +kernel

theorem codebook_chars_raw78 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock78 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock78 := by decide +kernel

theorem codebook_chars_raw79 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock79 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock79 := by decide +kernel

theorem codebook_chars_raw80 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock80 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock80 := by decide +kernel

theorem codebook_chars_raw81 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock81 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock81 := by decide +kernel

theorem codebook_chars_raw82 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock82 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock82 := by decide +kernel

theorem codebook_chars_raw83 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock83 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock83 := by decide +kernel

theorem codebook_chars_raw84 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock84 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock84 := by decide +kernel

theorem codebook_chars_raw85 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock85 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock85 := by decide +kernel

theorem codebook_chars_raw86 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock86 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock86 := by decide +kernel

theorem codebook_chars_raw87 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock87 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock87 := by decide +kernel

theorem codebook_chars_raw88 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock88 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock88 := by decide +kernel

theorem codebook_chars_raw89 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock89 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock89 := by decide +kernel

theorem codebook_chars_raw90 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock90 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock90 := by decide +kernel

theorem codebook_chars_raw91 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock91 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock91 := by decide +kernel

theorem codebook_chars_raw92 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock92 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock92 := by decide +kernel

theorem codebook_chars_raw93 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock93 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock93 := by decide +kernel

theorem codebook_chars_raw94 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock94 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock94 := by decide +kernel

theorem codebook_chars_raw95 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock95 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock95 := by decide +kernel

theorem codebook_chars_group3_proof :
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock72 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock72) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock73 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock73) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock74 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock74) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock75 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock75) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock76 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock76) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock77 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock77) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock78 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock78) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock79 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock79) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock80 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock80) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock81 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock81) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock82 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock82) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock83 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock83) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock84 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock84) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock85 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock85) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock86 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock86) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock87 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock87) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock88 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock88) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock89 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock89) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock90 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock90) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock91 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock91) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock92 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock92) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock93 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock93) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock94 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock94) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock95 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock95) :=
  ⟨codebook_chars_raw72, codebook_chars_raw73, codebook_chars_raw74, codebook_chars_raw75, codebook_chars_raw76, codebook_chars_raw77, codebook_chars_raw78, codebook_chars_raw79, codebook_chars_raw80, codebook_chars_raw81, codebook_chars_raw82, codebook_chars_raw83, codebook_chars_raw84, codebook_chars_raw85, codebook_chars_raw86, codebook_chars_raw87, codebook_chars_raw88, codebook_chars_raw89, codebook_chars_raw90, codebook_chars_raw91, codebook_chars_raw92, codebook_chars_raw93, codebook_chars_raw94, codebook_chars_raw95⟩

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
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock72 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock72) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock73 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock73) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock74 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock74) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock75 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock75) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock76 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock76) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock77 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock77) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock78 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock78) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock79 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock79) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock80 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock80) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock81 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock81) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock82 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock82) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock83 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock83) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock84 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock84) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock85 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock85) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock86 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock86) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock87 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock87) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock88 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock88) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock89 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock89) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock90 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock90) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock91 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock91) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock92 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock92) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock93 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock93) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock94 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock94) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock95 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock95) :=
  @Tile.Construction.Family.OriginELabelCert.codebook_chars_group3_proof
end
