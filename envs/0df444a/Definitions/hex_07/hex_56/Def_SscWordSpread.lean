-- Prove2me | Definitions.hex_07.hex_56.Def_SscWordSpread
-- name    : SscWordSpread
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:54.224243+00:00
-- url     : https://prove2.me/theorems/0756b116-02b9-5660-9256-962f0b6de564
-- title:
--   Expand binary modulus coefficients
-- statement:
--   Expand each digit to a field of the chosen width, including width zero.

import Definitions.hex_b3.hex_fc.Def_SscBinaryWord
import Definitions.hex_3f.hex_f4.Def_SscWordArithmetic

namespace Ssc.WordCode.WordSpread

open Block Resources BinaryWord

/-- Replace the first bit of a word; a field of width zero remains empty. -/
def field (b : Bool) : List Bool→List Bool | []=>[] | _::xs=>b::xs

def make (b : Bool) : Block 5 := series [assign 3 1,tail 3,push 3 b,append 2 3]
def chooseBit : Block 5 := WordArithmetic.select 0 make
def body : Block 5 := seq (branch 1 skip chooseBit chooseBit) (tail 0)
def loop : Block 5 := times 4 body
def program : Block 5 := series [clear 2,assign 4 0,loop]

theorem fieldLength (b : Bool) (w : List Bool) : (field b w).length=w.length := by cases w <;> rfl

private theorem effect (s : Store 5) :
    let b := (s 0).headD false
    let w := field b (s 1)
    body.proc.result s 0=(s 0).tail ∧ body.proc.result s 2=s 2++w ∧
    body.proc.result s 3=(if (s 1).isEmpty then s 3 else w) := by
  cases h : s 1 with
  | nil => simp (disch := decide) [body,branch,skip,seq,tail,Proc.choose,h,field,Function.update_of_ne]
  | cons z zs =>
    cases h0 : s 0 with
    | nil => cases z <;> simp (disch := decide) [body,branch,skip,seq,series,tail,push,append,assign,Proc.choose,
              h,h0,field,chooseBit,WordArithmetic.select,make,Function.update_of_ne]
    | cons x xs => cases z <;> cases x <;> simp (disch := decide) [body,branch,skip,seq,series,tail,push,append,assign,Proc.choose,
              h,h0,field,chooseBit,WordArithmetic.select,make,Function.update_of_ne]

private theorem polyBody : Poly body := by
  have makePoly (b) : Poly (make b) := poly_seq (assign_poly _ _) (poly_seq (tail_poly _)
    (poly_seq (push_poly _ _) (poly_seq (append_poly _ _) poly_skip)))
  have bitP := WordArithmetic.selectPoly (0:Fin 5) make makePoly
  exact poly_seq (branch_poly _ poly_skip bitP bitP) (tail_poly _)

private theorem growth : ChunkGrowth body 1 := by
  intro n s hn fit j
  obtain ⟨a,b,c⟩ := effect s
  fin_cases j
  · change (body.proc.result s 0).length≤_; rw [a]; have h := fit 0; simp; omega
  · change (body.proc.result s 1).length≤_; rw [body.frame 1 (by decide) s]; omega
  · change (body.proc.result s 2).length≤_; rw [b,List.length_append,fieldLength]; have := fit 2; omega
  · change (body.proc.result s 3).length≤_; rw [c]; split <;> (try rw [fieldLength]) <;> have := fit 3 <;> omega
  · change (body.proc.result s 4).length≤_; rw [body.frame 4 (by decide) s]; have := fit 4; omega

theorem polynomial : Poly program := poly_seq (clear_poly _) (poly_seq (assign_poly _ _)
  (poly_seq (poly_count_chunks 4 body (by decide) 1 (by decide) (body.frame _ (by decide)) polyBody growth) poly_skip))

private theorem iterations (xs : List Bool) (s : Store 5) (raw : s 0=xs) (how : s 4=xs) :
    loop.proc.result s 2=s 2++xs.flatMap (fun b=>field b (s 1)) := by
  have safe : (4:Fin 5)∉body.writes := by decide
  induction xs generalizing s with
  | nil =>
    have end_ := (Proc.repeat_empty 4 body.proc (body.frame 4 safe) s how).1
    change loop.proc.result s=s at end_
    simp [end_]
  | cons b xs ih =>
    let a := Function.update s (4:Fin 5) xs
    let t := body.proc.result a
    have rec_ := (Proc.repeat_step 4 body.proc (body.frame 4 safe) s b xs how).1
    change loop.proc.result s=loop.proc.result t at rec_
    have src : a 0=b::xs := (Function.update_of_ne (by decide : (0:Fin 5)≠4) _ _).trans raw
    have width : a 1=s 1 := Function.update_of_ne (by decide : (1:Fin 5)≠4) _ _
    have first : t 0=xs := (effect a).1.trans (by rw [src]; rfl)
    have count : t 4=xs := (body.frame 4 safe a).trans (Function.update_self ..)
    have saved : t 1=s 1 := (body.frame 1 (by decide) a).trans width
    have accum : t 2=s 2++field b (s 1) := by
      apply (effect a).2.1.trans
      rw [src,width,show a 2=s 2 by exact Function.update_of_ne (by decide : (2:Fin 5)≠4) _ _]; rfl
    rw [rec_,ih t first count,accum,saved,List.flatMap_cons,List.append_assoc]

def spread : Primitive where
  code := program
  eval xs w := xs.flatMap (fun b=>field b w)
  polynomial := polynomial
  correct s := by
    let t := (assign (4:Fin 5) 0).proc.result ((clear 2).proc.result s)
    have src : t 0=s 0 := by simp (disch := decide) [t,clear,assign,Function.update_of_ne]
    have ctr : t 4=s 0 := by simp (disch := decide) [t,clear,assign,Function.update_of_ne]
    have init : t 2=[] := by simp (disch := decide) [t,clear,assign,Function.update_of_ne]
    have w : t 1=s 1 := by simp (disch := decide) [t,clear,assign,Function.update_of_ne]
    change loop.proc.result t 2=_
    rw [iterations _ t src ctr,init,w,List.nil_append]

def unit : Primitive := ⟨storeBit 2 true,fun _ _=>[true],bit_poly _ _,by intro s; rfl⟩

end Ssc.WordCode.WordSpread


