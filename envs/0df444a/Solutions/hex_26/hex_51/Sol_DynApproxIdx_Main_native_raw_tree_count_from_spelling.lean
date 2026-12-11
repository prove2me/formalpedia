-- Prove2me | solution 1 for DynApproxIdx.Main.native_raw_tree_count_from_spelling
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T08:12:37.634296+00:00
-- url     : https://prove2.me/submissions/8e3c96d8-ba45-41bc-a446-fcd343fc43d7

import Definitions.hex_9b.hex_46.Def_DynApproxIdx_Main_NativeRawTreeCount

open DynApproxIdx.Main DynApproxIdx.Main.SignatureArena DynApproxIdx.Main.OrderedNameTable DynApproxIdx.Main.MeasuredSequence

private theorem goodCount {o : Ops Entry Measure} {h : ℕ} {t : Node} (g : Good o h t) :
    t.count=t.contents.length := by
  induction g with
  | leaf x => rfl
  | @two h a b ga gb iha ihb =>
    change a.count+b.count=(a.contents++b.contents).length
    rw [iha,ihb,List.length_append]
  | @three h a b c ga gb gc iha ihb ihc =>
    change a.count+b.count+c.count=(a.contents++b.contents++c.contents).length
    rw [iha,ihb,ihc,List.length_append,List.length_append]

private theorem encodeEntries (t : Node) : (encode t).raw.entries=t.contents := by
  induction t with
  | leaf x m => obtain ⟨k,n⟩:=x;rfl
  | two h c m a b iha ihb => simp [encode,Bin.raw,NativeOrderedLookup.Shape.entries,Tree.contents,iha,ihb]
  | three h c m a b d iha ihb ihd =>
    simp [encode,Bin.raw,NativeOrderedLookup.Shape.entries,Tree.contents,iha,ihb,ihd]

theorem solution : NativeRawTreeCount.Spec := by
  intro x L T sound spelled
  have len := spelled.length_eq
  simp only [List.length_map] at len
  cases x with
  | none => simp [optCount,NativeLetterIngress.entries] at len ⊢;exact len
  | some t =>
    have g := sound t rfl
    simp [optCount,NativeLetterIngress.entries,encodeEntries] at len ⊢
    rw [goodCount g];exact len
