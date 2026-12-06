-- Prove2me | Definitions.hex_48.hex_16.Def_SscWordProductValue
-- name    : SscWordProductValue
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:08.733332+00:00
-- url     : https://prove2.me/theorems/4816e5d2-c00d-581d-adf1-f71ec0c77c3d
-- title:
--   Correctness and bounds of the word multiplier
-- statement:
--   The concrete program computes a truncated product in eleven registers and does not enlarge the original maximum register width on return.

import Definitions.hex_5c.hex_9f.Def_SscWordProduct

namespace Ssc.WordProduct

open WordCode WordCode.Block WordCode.Resources

private theorem zeroValue {v} (r : Layout v) (xs : List Bool) (s : Store v) (co : s (counter r)=xs) :
    (zeros r).proc.result s (acc r)=List.replicate xs.length false++s (acc r) := by
  have safe : counter r∉(push (acc r) false).writes := by simp [counter,acc,push]
  induction xs generalizing s with
  | nil =>
    have h := Proc.repeat_empty (counter r) (push (acc r) false).proc ((push (acc r) false).frame _ safe) s co
    change (zeros r).proc.result s=s ∧ _ at h
    rw [h.1]; rfl
  | cons x xs ih =>
    let a := Function.update s (counter r) xs
    let t := (push (acc r) false).proc.result a
    have h := Proc.repeat_step (counter r) (push (acc r) false).proc ((push (acc r) false).frame _ safe) s x xs co
    change (zeros r).proc.result s=(zeros r).proc.result t ∧ _ at h
    have cnt : t (counter r)=xs := ((push (acc r) false).frame _ safe a).trans (by simp [a])
    have data : t (acc r)=false::s (acc r) := by
      simp [t,a,push,Function.update_of_ne (r.injective.ne (by decide : (8:Fin 11)≠10)),acc,counter]
    rw [h.1,ih t cnt,data,List.length_cons,List.replicate_add]
    simp [List.append_assoc]

theorem initResult {v} (r : Layout v) (s : Store v) :
    let z := (init r).proc.result s
    z (acc r)=List.replicate (s (multiplicand r)).length false ∧ z (msb r)=(s (multiplier r)).reverse ∧
    z (counter r)=(s (multiplier r)).reverse ∧ z (multiplier r)=[] ∧ z (multiplicand r)=s (multiplicand r) := by
  let a := (assign (counter r) (multiplicand r)).proc.result ((clear (acc r)).proc.result s)
  have aC : a (counter r)=s (multiplicand r) := by
    simp [a,assign,clear,multiplicand,acc,Function.update_of_ne (r.injective.ne (by decide : (6:Fin 11)≠8))]
  have aA : a (acc r)=[] := by
    simp [a,assign,clear,acc,counter,Function.update_of_ne (r.injective.ne (by decide : (8:Fin 11)≠10))]
  let b := (zeros r).proc.result a
  have ba : b (acc r)=List.replicate (s (multiplicand r)).length false := by simpa [b,aA] using zeroValue r _ a aC
  have same (j : Fin 11) (e : j≠8) (c : j≠10) : b (r j)=s (r j) := by
    have safe : r j∉(zeros r).writes := by simp [zeros,times,push,counter,acc,e,c]
    rw [show b (r j)=a (r j) from (zeros r).frame _ safe a]
    simp [a,assign,clear,counter,acc,Function.update_of_ne (r.injective.ne e),Function.update_of_ne (r.injective.ne c)]
  have bY := same 7 (by decide) (by decide)
  have bX := same 6 (by decide) (by decide)
  let c := (clear (msb r)).proc.result b
  let d := (moveRev (multiplier r) (msb r) (r.injective.ne (by decide))).proc.result c
  change (assign (counter r) (msb r)).proc.result d (acc r)=_ ∧
    (assign (counter r) (msb r)).proc.result d (msb r)=_ ∧ (assign (counter r) (msb r)).proc.result d (counter r)=_ ∧
    (assign (counter r) (msb r)).proc.result d (multiplier r)=_ ∧ (assign (counter r) (msb r)).proc.result d (multiplicand r)=_
  have lane (st : Store v) (i j : Fin 11) (w : List Bool) :
      Function.update st (r i) w (r j)=if j=i then w else st (r j) := by
    by_cases h : j=i <;> simp_all [Function.update_apply,r.injective.eq_iff]
  simp (disch := decide) [d,c,assign,moveRev,clear,transfer,acc,msb,counter,multiplicand,multiplier,lane,ba,bY,bX]

theorem foldRounds {v} (r : Layout v) (bits x : List Bool) (s : Store v)
    (ctrl : s (counter r)=bits) (data : s (msb r)=bits) (factor : s (multiplicand r)=x)
    (len : (s (acc r)).length=x.length) :
    (rounds r).proc.result s (acc r)=bits.foldl (nextWord x) (s (acc r)) := by
  have safe := stepAway r 10 (by decide) (by decide) (by decide)
  induction bits generalizing s with
  | nil =>
    have h := Proc.repeat_empty (counter r) (step r).proc ((step r).frame _ safe) s ctrl
    change (rounds r).proc.result s=s ∧ _ at h
    rw [h.1]; rfl
  | cons b bs ih =>
    let a := Function.update s (counter r) bs
    let z := (step r).proc.result a
    have h := Proc.repeat_step (counter r) (step r).proc ((step r).frame _ safe) s b bs ctrl
    change (rounds r).proc.result s=(rounds r).proc.result z ∧ _ at h
    have same (j : Fin 11) (ne_ : j≠10) : a (r j)=s (r j) := Function.update_of_ne (r.injective.ne ne_) _ _
    have ax : a (multiplicand r)=x := (same 6 (by decide)).trans factor
    have ad : a (msb r)=b::bs := (same 9 (by decide)).trans data
    have aa : a (acc r)=s (acc r) := same 8 (by decide)
    have inputSize : (a (acc r)).length=(a (multiplicand r)).length := by rw [ax,aa,len]
    obtain ⟨sum,tail⟩ := stepResult r a b bs ad inputSize
    change z (acc r)=_ at sum
    rw [ax,aa] at sum
    have count' : z (counter r)=bs := ((step r).frame _ safe a).trans (by simp [a])
    have factor' : z (multiplicand r)=x := ((step r).frame _ (stepAway r 6 (by decide) (by decide) (by decide)) a).trans ax
    have length' : (z (acc r)).length=x.length := by rw [sum]; exact nextLength _ _ _ len
    rw [h.1,ih z count' tail factor' length',sum,List.foldl_cons]

def productWord (x y : List Bool) := y.reverse.foldl (nextWord x) (List.replicate x.length false)

theorem run {v} (r : Layout v) (s : Store v) :
    (program r).proc.result s (acc r)=productWord (s (multiplicand r)) (s (multiplier r)) := by
  let a := (init r).proc.result s
  obtain ⟨z,data,ctrl,_,factor⟩ := initResult r s
  change a (acc r)=_ at z
  have size : (a (acc r)).length=(s (multiplicand r)).length := by rw [z,List.length_replicate]
  have eq := foldRounds r _ _ a ctrl data factor size
  change (rounds r).proc.result a (acc r)=_
  simpa only [productWord,z] using eq

theorem stable {v} (r : Layout v) : Stable (program r) := by
  intro n s hn hs
  let a := (init r).proc.result s
  obtain ⟨z,data,ctrl,emp,_⟩ := initResult r s
  have fit : Fits a n := by
    intro j
    by_cases e₈ : j=acc r
    · subst j; simpa [a,z] using hs (multiplicand r)
    by_cases e₉ : j=msb r
    · subst j; simpa [a,data] using hs (multiplier r)
    by_cases e₁₀ : j=counter r
    · subst j; simpa [a,ctrl] using hs (multiplier r)
    by_cases e₇ : j=multiplier r
    · subst j; simp [a,emp]
    have safe : j∉(init r).writes := by
      simp [init,series,seq,skip,clear,assign,zeros,times,push,moveRev,e₇,e₈,e₉,e₁₀]
    rw [show a j=s j from (init r).frame j safe s]
    exact hs j
  exact times_stable (counter r) (step r) (stepAway r 10 (by decide) (by decide) (by decide)) (stepStable r) n a hn fit

end Ssc.WordProduct


