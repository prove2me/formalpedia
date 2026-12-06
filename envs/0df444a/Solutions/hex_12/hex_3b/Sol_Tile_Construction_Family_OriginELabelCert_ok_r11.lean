-- Prove2me | solution 1 for Tile.Construction.Family.OriginELabelCert.ok_r11
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-23T01:35:13.608884+00:00
-- url     : https://prove2.me/submissions/1e902b6a-3840-4b99-949d-249070d8edc0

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

theorem sub_snoc (p : List Bool) (b : Bool) (t : T (List Char)) :
    sub (p ++ [b]) t = child b (sub p t) := by
  simp [sub, List.foldl_append]

theorem okT_split (t : T (List Char)) :
    okT t = (okT (child false t) && okT (child true t) && bnd t) := by
  cases t with
  | leaf => rfl
  | node n l v r => simp only [okT, child, bnd, Bool.and_assoc, if_true]; rfl

theorem ok_r1100 : okT (sub [true, true, false, false] charsTree) = true := by decide +kernel

theorem ok_r1101 : okT (sub [true, true, false, true] charsTree) = true := by decide +kernel

theorem ok_r1110 : okT (sub [true, true, true, false] charsTree) = true := by decide +kernel

theorem ok_r1111 : okT (sub [true, true, true, true] charsTree) = true := by decide +kernel

theorem bnd_r110 : bnd (sub [true, true, false] charsTree) = true := by decide +kernel

theorem ok_r110 : okT (sub [true, true, false] charsTree) = true := by
  rw [okT_split, ← sub_snoc, ← sub_snoc]
  simp only [List.nil_append, List.cons_append, ok_r1100, ok_r1101, bnd_r110, Bool.and_self]

theorem bnd_r111 : bnd (sub [true, true, true] charsTree) = true := by decide +kernel

theorem ok_r111 : okT (sub [true, true, true] charsTree) = true := by
  rw [okT_split, ← sub_snoc, ← sub_snoc]
  simp only [List.nil_append, List.cons_append, ok_r1110, ok_r1111, bnd_r111, Bool.and_self]

theorem bnd_r11 : bnd (sub [true, true] charsTree) = true := by decide +kernel

theorem ok_r11_proof : okT (sub [true, true] charsTree) = true := by
  rw [okT_split, ← sub_snoc, ← sub_snoc]
  simp only [List.nil_append, List.cons_append, ok_r110, ok_r111, bnd_r11, Bool.and_self]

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
    okT (sub [true, true] charsTree) = true :=
  @Tile.Construction.Family.OriginELabelCert.ok_r11_proof
end
