-- Prove2me | Definitions.hex_92.hex_ff.Def_SscExpandBits
-- name    : SscExpandBits
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:52.967382+00:00
-- url     : https://prove2.me/theorems/92ff7954-fcd5-5419-a6ed-cb1a99945c69
-- title:
--   Finite code for encoding bit strings
-- statement:
--   A fixed register program replaces each input bit by a fixed word in the original order, with polynomial instruction cost.

import Definitions.hex_81.hex_2f.Def_SscWordArithmeticBounds

namespace Ssc.WordCode.ExpandBits

open Block Resources

/-- Emit a fixed bit sequence by pushing its bits in order on a reversed output stack. -/
def emit {v} (i : Fin v) (xs : List Bool) : Block v := series (xs.map (push i))

theorem emitted {v} (i : Fin v) (xs : List Bool) (s : Store v) :
    (emit i xs).proc.result s i=xs.reverse++s i := by
  induction xs generalizing s with
  | nil => rfl
  | cons b xs ih =>
    change (emit i xs).proc.result ((push i b).proc.result s) i=_
    simp [ih,push,List.append_assoc]

theorem protect {v} (i j : Fin v) (different : i≠j) (xs : List Bool) : j∉(emit i xs).writes := by
  induction xs with
  | nil => simp [emit,series,skip]
  | cons b xs ih => change j∉(seq (push i b) (emit i xs)).writes; simp [seq,push,Ne.symm different,ih]

theorem emitPoly {v} (i : Fin v) (xs : List Bool) : Poly (emit i xs) :=
  series_poly _ (by intro x hx; obtain ⟨b,_,rfl⟩ := List.mem_map.mp hx; exact push_poly _ _)

theorem emitGrowth {v} (i : Fin v) (xs : List Bool) : Growth (emit i xs) xs.length := by
  induction xs with
  | nil => exact stable_skip
  | cons b xs ih =>
    change Growth (seq (push i b) (emit i xs)) (xs.length+1)
    simpa only [Nat.add_comm 1] using growth_seq (push_growth i b) ih

def body (f : Bool→List Bool) : Block 4 := seq (WordArithmetic.select 0 (fun b=>emit 3 (f b))) (Block.tail 0)

theorem safe (f : Bool→List Bool) : (1:Fin 4)∉(body f).writes := by
  simp [body,seq,WordArithmetic.select,branch,Block.tail,protect _ _ (by decide : (3:Fin 4)≠1)]

def loop (f : Bool→List Bool) := times 1 (body f) (safe f)

def program (f : Bool→List Bool) : Block 4 := series [assign 1 0,clear 3,loop f,clear 2,moveRev 3 2]

theorem polynomial (f : Bool→List Bool) : Poly (program f) := by
  let m := max (f false).length (f true).length
  have step : Poly (body f) := poly_seq (WordArithmetic.selectPoly _ _ (fun b=>emitPoly _ (f b))) (tail_poly _)
  have cost (b : Bool) : Growth (emit (3:Fin 4) (f b)) m := by
    intro n s hn hs
    apply fits_mono (emitGrowth 3 (f b) n s hn hs)
    have h : (f b).length≤m := by
      cases b
      · exact Nat.le_max_left _ _
      · exact Nat.le_max_right _ _
    omega
  have h : Growth (body f) m := growth_seq (WordArithmetic.selectGrowth _ _ cost) (tail_stable _)
  exact poly_seq (assign_poly _ _) (poly_seq (clear_poly _) (poly_seq (times_poly 1 _ (safe f) step h)
    (poly_seq (clear_poly _) (poly_seq (move_poly _ _ _) poly_skip))))

private theorem column (f : Bool→List Bool) (s : Store 4) (b : Bool) (xs : List Bool) (input : s 0=b::xs) :
    let t := (body f).proc.result s
    t 0=xs ∧ t 1=s 1 ∧ t 3=(f b).reverse++s 3 := by
  let a := (emit (3:Fin 4) (f b)).proc.result s
  have x : a 0=s 0 := (emit 3 (f b)).frame 0 (protect _ _ (by decide) _) s
  have y : a 1=s 1 := (emit 3 (f b)).frame 1 (protect _ _ (by decide) _) s
  have z : a 3=(f b).reverse++s 3 := emitted _ _ _
  simp only [body,seq,Proc.seq_result,WordArithmetic.selectRun _ _ _ b xs input]
  change (Block.tail 0).proc.result a 0=xs ∧ (Block.tail 0).proc.result a 1=_ ∧ (Block.tail 0).proc.result a 3=_
  simp (disch := decide) [Block.tail,x,y,z,input,Function.update_of_ne]

private theorem expanding (f : Bool→List Bool) (xs : List Bool) (s : Store 4) (input : s 0=xs) (count : s 1=xs) :
    (loop f).proc.result s 3=(xs.flatMap f).reverse++s 3 := by
  induction xs generalizing s with
  | nil =>
    have h := (Proc.repeat_empty 1 (body f).proc ((body f).frame 1 (safe f)) s count).1
    change (loop f).proc.result s=s at h
    simp [h]
  | cons b xs ih =>
    let a := Function.update s (1:Fin 4) xs
    let t := (body f).proc.result a
    have h := (Proc.repeat_step 1 (body f).proc ((body f).frame 1 (safe f)) s b xs count).1
    change (loop f).proc.result s=(loop f).proc.result t at h
    obtain ⟨x,c,z⟩ := column f a b xs (by simpa (disch := decide) [a,Function.update_of_ne] using input)
    have ct : t 1=xs := c.trans (Function.update_self ..)
    have zz : t 3=(f b).reverse++s 3 := by simpa (disch := decide) [a,Function.update_of_ne] using z
    rw [h,ih t x ct,zz]; simp [List.append_assoc]

theorem run (f : Bool→List Bool) (s : Store 4) : (program f).proc.result s 2=(s 0).flatMap f := by
  let a := (clear (3:Fin 4)).proc.result ((assign 1 0).proc.result s)
  have x : a 0=s 0 := by simp (disch := decide) [a,clear,assign,Function.update_of_ne]
  have c : a 1=s 0 := by simp (disch := decide) [a,clear,assign,Function.update_of_ne]
  have z : a 3=[] := by simp [a,clear]
  let t := (loop f).proc.result a
  have result : t 3=((s 0).flatMap f).reverse := by simpa [z] using expanding f (s 0) a x c
  change (moveRev 3 2).proc.result ((clear 2).proc.result t) 2=_
  simp (disch := decide) [moveRev,transfer,clear,Function.update_of_ne,result]

end Ssc.WordCode.ExpandBits


