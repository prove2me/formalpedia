-- Prove2me | solution 1 for Tile.Construction.Family.OriginELabelCert.codebook_chars_group6
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-23T01:38:38.436538+00:00
-- url     : https://prove2.me/submissions/c15fffe7-c705-43b5-ab1a-8ee197371e2a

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

theorem codebook_chars_raw144 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock144 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock144 := by decide +kernel

theorem codebook_chars_raw145 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock145 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock145 := by decide +kernel

theorem codebook_chars_raw146 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock146 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock146 := by decide +kernel

theorem codebook_chars_raw147 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock147 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock147 := by decide +kernel

theorem codebook_chars_raw148 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock148 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock148 := by decide +kernel

theorem codebook_chars_raw149 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock149 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock149 := by decide +kernel

theorem codebook_chars_raw150 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock150 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock150 := by decide +kernel

theorem codebook_chars_raw151 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock151 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock151 := by decide +kernel

theorem codebook_chars_raw152 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock152 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock152 := by decide +kernel

theorem codebook_chars_raw153 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock153 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock153 := by decide +kernel

theorem codebook_chars_raw154 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock154 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock154 := by decide +kernel

theorem codebook_chars_raw155 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock155 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock155 := by decide +kernel

theorem codebook_chars_raw156 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock156 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock156 := by decide +kernel

theorem codebook_chars_raw157 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock157 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock157 := by decide +kernel

theorem codebook_chars_raw158 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock158 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock158 := by decide +kernel

theorem codebook_chars_raw159 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock159 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock159 := by decide +kernel

theorem codebook_chars_raw160 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock160 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock160 := by decide +kernel

theorem codebook_chars_raw161 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock161 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock161 := by decide +kernel

theorem codebook_chars_raw162 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock162 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock162 := by decide +kernel

theorem codebook_chars_raw163 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock163 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock163 := by decide +kernel

theorem codebook_chars_raw164 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock164 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock164 := by decide +kernel

theorem codebook_chars_raw165 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock165 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock165 := by decide +kernel

theorem codebook_chars_raw166 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock166 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock166 := by decide +kernel

theorem codebook_chars_raw167 : Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock167 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock167 := by decide +kernel

theorem codebook_chars_group6_proof :
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock144 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock144) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock145 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock145) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock146 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock146) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock147 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock147) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock148 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock148) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock149 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock149) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock150 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock150) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock151 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock151) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock152 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock152) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock153 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock153) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock154 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock154) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock155 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock155) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock156 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock156) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock157 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock157) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock158 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock158) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock159 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock159) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock160 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock160) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock161 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock161) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock162 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock162) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock163 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock163) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock164 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock164) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock165 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock165) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock166 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock166) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock167 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock167) :=
  ⟨codebook_chars_raw144, codebook_chars_raw145, codebook_chars_raw146, codebook_chars_raw147, codebook_chars_raw148, codebook_chars_raw149, codebook_chars_raw150, codebook_chars_raw151, codebook_chars_raw152, codebook_chars_raw153, codebook_chars_raw154, codebook_chars_raw155, codebook_chars_raw156, codebook_chars_raw157, codebook_chars_raw158, codebook_chars_raw159, codebook_chars_raw160, codebook_chars_raw161, codebook_chars_raw162, codebook_chars_raw163, codebook_chars_raw164, codebook_chars_raw165, codebook_chars_raw166, codebook_chars_raw167⟩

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
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock144 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock144) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock145 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock145) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock146 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock146) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock147 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock147) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock148 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock148) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock149 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock149) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock150 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock150) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock151 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock151) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock152 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock152) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock153 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock153) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock154 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock154) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock155 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock155) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock156 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock156) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock157 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock157) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock158 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock158) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock159 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock159) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock160 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock160) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock161 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock161) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock162 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock162) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock163 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock163) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock164 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock164) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock165 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock165) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock166 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock166) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock167 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock167) :=
  @Tile.Construction.Family.OriginELabelCert.codebook_chars_group6_proof
end
