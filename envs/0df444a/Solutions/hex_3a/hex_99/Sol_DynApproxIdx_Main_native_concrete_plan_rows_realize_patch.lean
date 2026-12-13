-- Prove2me | solution 1 for DynApproxIdx.Main.native_concrete_plan_rows_realize_patch
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T02:37:41.154921+00:00
-- url     : https://prove2.me/submissions/b487e308-8a34-4544-aa2e-4b63e8c717fb

import Definitions.hex_1a.hex_23.Def_DynApproxIdx_Main_NativeConcretePlanRowsRealizePatch
import Theorems.hex_d5.hex_e1.Thm_DynApproxIdx_Main_native_concrete_replacement_rows

open DynApproxIdx.Main
open NativeConcretePlanRowsRealizePatch NativeConcretePlanPatchRows
open NativeExecuteEditLayer NativeExecutePatchPair
open NativeReplacementTree NumericParsePass NativeFaithfulExtend

private theorem decodeHandles (L : List ParseSymbol) (ids : List ℕ) (ss : List ParseSymbol)
    (h : spells L ids ss) : ids.map (vocDec L) = ss := by
  have hdecode : ∀ ids ss, List.Forall₂ (fun i a => L[i]? = some a) ids ss →
      ids.map (vocDec L) = ss := by
    intro ids ss hrel
    induction hrel with
    | nil => rfl
    | @cons i a ids ss hit tail ih => simp [vocDec, hit, ih]
  exact hdecode _ _ (by simpa [spells] using h)

private theorem decodeRows (t : OrderedNameTable.Table) (xs : List Item)
    (L ss : List ParseSymbol) (h : spells L (pack t xs).1 ss) :
    (namedRows t xs).map (fun r => vocDec L r.2) = ss := by
  have hids := (native_concrete_replacement_rows t xs).2.2
  calc
    (namedRows t xs).map (fun r => vocDec L r.2) =
        ((namedRows t xs).map Prod.snd).map (vocDec L) := by simp [List.map_map]
    _ = (pack t xs).1.map (vocDec L) := by rw [hids]
    _ = ss := decodeHandles L (pack t xs).1 ss h

theorem solution : NativeConcretePlanRowsRealizePatch.Spec := by
  intro p Lold Lnew holdTarget hnewTarget holdSpell hnewSpell
  constructor
  · simpa [NativeConcretePlanPatchRows.oldRows] using
      decodeRows p.dictionary (p.left.rows p.edges p.current.sides) Lold p.patch.old holdSpell
  · simpa [NativeConcretePlanPatchRows.newRows, NativeExecuteEditLayer.Plan.middleTable] using
      decodeRows p.middleTable (p.right.rows p.edges p.current.sides) Lnew p.patch.new hnewSpell

