-- Prove2me | Definitions.hex_81.hex_2f.Def_SscWordArithmeticBounds
-- name    : SscWordArithmeticBounds
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:31.229018+00:00
-- url     : https://prove2.me/theorems/812fdb2a-450c-5b18-b4fc-1f36ae12ae98
-- title:
--   Run bounds for binary arithmetic
-- statement:
--   The programs have polynomial instruction bounds and preserve the maximum word width.

import Definitions.hex_3f.hex_f4.Def_SscWordArithmetic

namespace Ssc.WordCode.Resources

theorem eachCount {v} (i : Fin v) (b : Block v) (safe : i∉b.writes) (property : Store v→Prop)
    (next : ∀ s bit tail, s i=bit::tail → property s → property (b.proc.result (Function.update s i tail))) :
    ∀ s, property s → property ((Block.times i b safe).proc.result s) := by
  intro s init
  generalize h : s i=w
  induction w generalizing s with
  | nil =>
    have end_ := Proc.repeat_empty i b.proc (b.frame i safe) s h
    change (Block.times i b safe).proc.result s=s ∧ _ at end_
    rw [end_.1]; exact init
  | cons x xs ih =>
    have step := Proc.repeat_step i b.proc (b.frame i safe) s x xs h
    let a := Function.update s i xs
    let t := b.proc.result a
    change (Block.times i b safe).proc.result s=(Block.times i b safe).proc.result t ∧ _ at step
    rw [step.1]
    exact ih t (next s x xs h init) ((b.frame i safe a).trans (by simp [a]))

theorem reverse_stable {v} (x y : Fin v) (diff : x≠y) :
    Stable (Block.seq (Block.clear y) (Block.moveRev x y diff)) := by
  intro n s hn hs
  let a := Function.update s y []
  have fit : Fits a n := fits_update hs y [] (by simp)
  change Fits (Function.update (Function.update a x []) y ((a x).reverse++a y)) n
  apply fits_update (fits_update fit x [] (by simp))
  simp [a,Function.update_of_ne diff,hs x]

end Ssc.WordCode.Resources

namespace Ssc.WordArithmetic

open WordCode WordCode.Block WordCode.Resources

private theorem selectAny {v} (i : Fin v) (f : Bool→Block v) (s : Store v) :
    (select i f).proc.result s=(f ((s i).headD false)).proc.result s := by
  cases h : s i with
  | nil => simp [select,branch,h,Proc.choose]
  | cons b xs => cases b <;> simp [select,branch,h,Proc.choose]

private theorem laneUpdate {v} (r : Layout v) (s : Store v) (i j : Fin 6) (word : List Bool) :
    Function.update s (r i) word (r j)=if j=i then word else s (r j) := by
  by_cases h : j=i
  · simp [h]
  · simp [h,r.injective.ne h]

private theorem revLength {v} (r : Layout v) (sub : Bool) (s : Store v) :
    (((column r sub).proc.result s) (rev r)).length=(s (rev r)).length+1 := by
  simp (disch := decide) [column,selectAny,seq,storeBit,Block.tail,push,clear,rev,sx,sy,carry,laneUpdate]

private theorem columnFits {v} (r : Layout v) (sub : Bool) (s : Store v) (n : ℕ) (hn : 2≤n)
    (sizes : Fits s n) (room : (s (rev r)).length<n) : Fits ((column r sub).proc.result s) n := by
  let x := (s (sx r)).headD false
  let y := (s (sy r)).headD false ^^ sub
  let c := (s (carry r)).headD false
  let A := (push (rev r) (bitSum x y c)).proc.result s
  have init : Fits A n := fits_update sizes (rev r) _ (by simp; omega)
  have mid := bit_stable (carry r) (bitCarry x y c) n A hn init
  have finish := (growth_seq (tail_stable (sx r)) (tail_stable (sy r))) n _ hn mid
  simp only [column,seq,Proc.seq_result,selectAny]
  exact finish

theorem stable {v} (r : Layout v) (sub : Bool) : Stable (program r sub) := by
  intro n s hn hs
  let a := (setup r sub).proc.result s
  have start : Stable (setup r sub) := growth_seq (clear_stable _) (growth_seq (bit_stable _ _)
    (growth_seq (assign_stable _ _) stable_skip))
  have init := start n s hn hs
  let room := fun t : Store v => Fits t n ∧ (t (rev r)).length+(t (count r)).length≤n
  have ready : room a := by
    refine ⟨init,?_⟩
    simp (disch := decide) [a,setup,series,seq,skip,clear,push,storeBit,assign,rev,carry,count,sx,laneUpdate]
    exact hs _
  have each (t : Store v) (x : Bool) (xs : List Bool) (h : t (count r)=x::xs) (cert : room t) :
      room ((column r sub).proc.result (Function.update t (count r) xs)) := by
    obtain ⟨bounded,fit⟩ := cert
    simp only [h,List.length_cons] at fit
    let new_ := Function.update t (count r) xs
    have rc : new_ (rev r)=t (rev r) := by simp (disch := decide) [new_,rev,count,laneUpdate]
    have ok : Fits new_ n := fits_update bounded (count r) xs (by omega)
    have co : (column r sub).proc.result new_ (count r)=xs := ((column r sub).frame _ (counterSafe r sub) new_).trans (by simp [new_])
    refine ⟨columnFits r sub new_ n hn ok (by rw [rc]; omega),?_⟩
    change ((column r sub).proc.result new_ (rev r)).length+((column r sub).proc.result new_ (count r)).length≤n
    rw [co,revLength,rc]; omega
  have last := eachCount (count r) (column r sub) (counterSafe r sub) room each a ready
  exact reverse_stable (rev r) (dst r) (r.injective.ne (by decide)) n _ hn last.1

end Ssc.WordArithmetic


