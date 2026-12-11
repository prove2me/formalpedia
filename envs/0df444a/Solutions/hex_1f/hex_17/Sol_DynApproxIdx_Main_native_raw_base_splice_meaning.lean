-- Prove2me | solution 1 for DynApproxIdx.Main.native_raw_base_splice_meaning
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T22:52:45.599307+00:00
-- url     : https://prove2.me/submissions/c8635165-55f8-4c5e-b627-46270c8cfbfb

import Definitions.hex_6b.hex_15.Def_DynApproxIdx_Main_NativeRawBaseEditMeaning
import Theorems.hex_94.hex_0e.Thm_DynApproxIdx_Main_measured_sequence_splice

open DynApproxIdx.Main DynApproxIdx.Main.NativeRawBaseEditMeaning
open DynApproxIdx.Main.MeasuredSequence DynApproxIdx.Main.OrderedNameTable DynApproxIdx.Main.SignatureArena
open DynApproxIdx.Main.NativeLetterIngress (Edit entries)
open DynApproxIdx.Main.NumericParsePass (spells)
set_option maxHeartbeats 1500000

private def last (xs : List OrderedNameTable.Entry) : Measure := xs.getLast?.map (fun x=>digits x.1)

private theorem listSplice (old replacement : Table) (i n : ℕ) (sound : Sound orderOps old) (rep : Sound orderOps replacement) :
    Sound orderOps (splice orderOps old i n replacement) ∧
    MeasuredSequence.flatten (splice orderOps old i n replacement)=
      (MeasuredSequence.flatten old).take i++MeasuredSequence.flatten replacement++((MeasuredSequence.flatten old).drop i).drop n := by
  apply (measured_sequence_splice _ _ orderOps last (by intro x;rfl) ?_).1 _ _ _ _ sound rep
  intro xs ys
  simp only [last,List.getLast?_append,orderOps]
  cases ys.getLast? <;> rfl

private theorem encoded (t : Node) : (encode t).raw.entries=t.contents := by
  induction t with
  | leaf a b =>
    cases a
    rfl
  | two _ _ _ a b ia ib =>
    change (encode a).raw.entries++(encode b).raw.entries=a.contents++b.contents
    rw [ia,ib]
  | three _ _ _ a b c ia ib ic =>
    change (encode a).raw.entries++((encode b).raw.entries++(encode c).raw.entries)=a.contents++b.contents++c.contents
    rw [ia,ib,ic,List.append_assoc]

private theorem unwrap (x : Table) : entries (x.map encode)=MeasuredSequence.flatten x := by
  cases x with
  | none => rfl
  | some t => simpa [entries,MeasuredSequence.flatten] using encoded t

private theorem withPrefix {L L' : List ParseSymbol} {i : ℕ} {a : ParseSymbol} (extend_ : L <+: L') (h : L[i]?=some a) :
    L'[i]?=some a := by
  obtain ⟨suffix,rfl⟩:=extend_
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose,h]

private theorem takeBoth {L : List ParseSymbol} {xs : List ℕ} {ys : List ParseSymbol}
    (ss : spells L xs ys) (i : ℕ) : spells L (xs.take i) (ys.take i) := by
  induction ss generalizing i with
  | nil => simpa [spells] using (List.Forall₂.nil : spells L [] [])
  | cons h t ih =>
    cases i with
    | zero => exact .nil
    | succ i => exact .cons h (ih i)

private theorem dropBoth {L : List ParseSymbol} {xs : List ℕ} {ys : List ParseSymbol}
    (ss : spells L xs ys) (i : ℕ) : spells L (xs.drop i) (ys.drop i) := by
  induction ss generalizing i with
  | nil => simpa [spells] using (List.Forall₂.nil : spells L [] [])
  | cons h t ih =>
    cases i with
    | zero => exact .cons h t
    | succ i => exact ih i

private theorem appendBoth {L : List ParseSymbol} {xs ys : List ℕ} {a b : List ParseSymbol}
    (first : spells L xs a) (next : spells L ys b) : spells L (xs++ys) (a++b) := by
  induction first with
  | nil => exact next
  | cons h t ih => exact .cons h ih

private theorem replacementSound (e : Edit) (id : ℕ) : Sound orderOps (replacement e id) := by
  cases e with
  | insertion a =>
    intro t ht
    simp [replacement] at ht
    subst t
    constructor
  | deletion => simp [Sound,replacement]

theorem solution : NativeRawBaseEditMeaning.Spec := by
  intro old L L' T e i id sound extend_ name data
  have fit := replacementSound e id
  obtain ⟨correct,order⟩:=listSplice old (replacement e id) i e.oldLength sound fit
  have before : spells L' ((MeasuredSequence.flatten old).map Prod.snd) (T.map ParseSymbol.letter) := by
    rw [unwrap] at data
    exact data.imp (fun _ _ h=>withPrefix extend_ h)
  refine ⟨fit,correct,?_⟩
  rw [unwrap,show edited e old i id=splice orderOps old i e.oldLength (replacement e id) from rfl,order]
  simp only [List.map_append,List.map_take,List.map_drop]
  cases e with
  | insertion a =>
    have word : L'[id]?=some (.letter a) := name
    simpa [Edit.operation,Edit.oldLength,Op.apply,replacement,MeasuredSequence.flatten,Tree.contents] using
      appendBoth (appendBoth (takeBoth before i) (List.Forall₂.cons word .nil)) (dropBoth before i)
  | deletion =>
    rw [show (Edit.deletion.operation i).apply T=T.take i++T.drop (i+1) by simp [Edit.operation,Op.apply,List.eraseIdx_eq_take_drop_succ]]
    simpa [Edit.oldLength,replacement,MeasuredSequence.flatten,List.drop_drop] using
      appendBoth (takeBoth before i) (dropBoth before (i+1))
