-- Prove2me | Definitions.hex_b6.hex_ff.Def_SscBoundedIndexRun
-- name    : SscBoundedIndexRun
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:05:01.970296+00:00
-- url     : https://prove2.me/theorems/b6ff7d6b-057b-5290-9811-e5af06be9bba
-- title:
--   Correctness of the bounded binary mode reader
-- statement:
--   The decoded unary count is the minimum of the numeric input and the supplied limit.

import Definitions.hex_26.hex_95.Def_SscBoundedIndex

namespace Ssc.WordCode.BoundedIndex

open Block Resources

theorem digit (s : Store 8) (b : Bool) (xs : List Bool) (n : ℕ) (bit : s 3=b::xs)
    (value : s 2=List.replicate n true) :
    let t := body.proc.result s
    t 0=s 0 ∧ t 1=s 1 ∧ t 3=xs ∧ t 2=List.replicate (next (s 1).length n b) true := by
  have ⟨c,w,out,t,_⟩ := bodyFacts s
  have x := doubled s b xs bit
  have represented : twice.proc.result s 2=List.replicate (2*n+(if b then 1 else 0)) true := by
    rw [x,value]
    cases b <;> simp [two_mul,List.replicate_succ]
  rw [represented,clip] at out
  exact ⟨c,w,by simpa [bit] using t,out⟩

private theorem walk (xs : List Bool) (n : ℕ) (s : Store 8) (ctrl : s 0=xs) (src : s 3=xs)
    (val : s 2=List.replicate n true) :
    loop.proc.result s 2=List.replicate (xs.foldl (next (s 1).length) n) true := by
  have safe : (0:Fin 8)∉body.writes := by decide
  induction xs generalizing n s with
  | nil =>
    have h := (Proc.repeat_empty 0 body.proc (body.frame 0 safe) s ctrl).1
    change loop.proc.result s=s at h
    simp [h,val]
  | cons b xs ih =>
    let a := Function.update s (0:Fin 8) xs
    let t := body.proc.result a
    have h := (Proc.repeat_step 0 body.proc (body.frame 0 safe) s b xs ctrl).1
    change loop.proc.result s=loop.proc.result t at h
    obtain ⟨cnt,w,raw,number⟩ := digit a b xs n (by simpa (disch := decide) [a,Function.update_of_ne] using src)
      (by simpa (disch := decide) [a,Function.update_of_ne] using val)
    have size : t 1=s 1 := w.trans (by simp (disch := decide) [a,Function.update_of_ne])
    have count : t 0=xs := cnt.trans (Function.update_self ..)
    have nn : t 2=List.replicate (next (s 1).length n b) true := by simpa (disch := decide) [a,Function.update_of_ne] using number
    have more := ih _ t count raw nn
    simpa only [h,List.foldl_cons,size] using more

private theorem fromBits (cap : ℕ) (xs : List Bool) : xs.reverse.foldl (next cap) 0=min cap (bitsValue xs) := by
  induction xs with
  | nil => simp [bitsValue]
  | cons b xs ih =>
    rw [List.reverse_cons,List.foldl_append,ih]
    change min cap (2*min cap (bitsValue xs)+(if b then 1 else 0))=min cap ((if b then 1 else 0)+2*bitsValue xs)
    omega

/-- Convert an index to a unary word while saturating at the size supplied by the caller.
Every prefix of the binary input is processed in polynomial time and bounded space. -/
theorem run (s : Store 8) : program.proc.result s 2=List.replicate (min (s 1).length (bitsValue (s 0))) true := by
  let t := init.proc.result s
  have c : t 0=(s 0).reverse := by
    simp (disch := decide) [t,init,series,seq,moveRev,transfer,assign,clear,skip,Function.update_of_ne]
  have x : t 3=(s 0).reverse := by
    simp (disch := decide) [t,init,series,seq,moveRev,transfer,assign,clear,skip,Function.update_of_ne]
  have v : t 2=List.replicate 0 true := by simp [t,init,series,seq,clear,skip]
  have w : t 1=s 1 := init.frame 1 (by decide) s
  change loop.proc.result t 2=_
  rw [walk _ 0 t c x v,w,fromBits]

end Ssc.WordCode.BoundedIndex


