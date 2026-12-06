-- Prove2me | Definitions.hex_3f.hex_f4.Def_SscWordArithmetic
-- name    : SscWordArithmetic
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:10.581714+00:00
-- url     : https://prove2.me/theorems/3ff4ad16-c48a-51f0-ae7b-cf0ce1bf2c4d
-- title:
--   Binary addition and subtraction in word registers
-- statement:
--   Finite stack programs perform addition or subtraction one bit at a time with a carried bit.

import Definitions.hex_a3.hex_49.Def_SscUnaryResources
import Definitions.hex_48.hex_69.Def_SscArithmetic

namespace Ssc.WordArithmetic

open WordCode WordCode.Block WordCode.Resources

abbrev Layout (v : ℕ) := Fin 6 ↪ Fin v

@[local simp] private theorem laneUpdate {v} (r : Layout v) (s : Store v) (i j : Fin 6) (word : List Bool) :
    Function.update s (r i) word (r j)=if j=i then word else s (r j) := by
  by_cases h : j=i
  · simp [h]
  · simp [h,r.injective.ne h]

def select {v} (i : Fin v) (f : Bool → Block v) := branch i (f false) (f false) (f true)

abbrev sx {v} (r : Layout v) := r 0
abbrev sy {v} (r : Layout v) := r 1
abbrev carry {v} (r : Layout v) := r 2
abbrev rev {v} (r : Layout v) := r 3
abbrev dst {v} (r : Layout v) := r 4
abbrev count {v} (r : Layout v) := r 5

/-- Subtraction uses the complemented second operand and a carry-in of one. -/
def column {v} (r : Layout v) (sub : Bool) : Block v :=
  let digit := select (sx r) (fun a => select (sy r) (fun y => select (carry r) (fun c =>
    let b := y ^^ sub
    seq (push (rev r) (bitSum a b c)) (storeBit (carry r) (bitCarry a b c)))))
  seq digit (seq (Block.tail (sx r)) (Block.tail (sy r)))

theorem counterSafe {v} (r : Layout v) (sub : Bool) : count r∉(column r sub).writes := by
  simp (disch := decide) [column,select,branch,seq,Block.tail,push,clear,storeBit,sx,sy,carry,rev,count] <;> decide

def columns {v} (r : Layout v) (sub : Bool) : Block v := times (count r) (column r sub) (counterSafe r sub)

def setup {v} (r : Layout v) (sub : Bool) : Block v :=
  series [clear (rev r),storeBit (carry r) sub,assign (count r) (sx r)]

def finish {v} (r : Layout v) : Block v := seq (clear (dst r))
  (moveRev (rev r) (dst r) (r.injective.ne (by decide)))

def program {v} (r : Layout v) (sub : Bool) : Block v := seq (setup r sub) (seq (columns r sub) (finish r))

theorem selectPoly {v} (i : Fin v) (f : Bool→Block v) (known : ∀ x, Poly (f x)) : Poly (select i f) :=
  branch_poly i (known false) (known false) (known true)

theorem selectGrowth {v} (i : Fin v) (f : Bool→Block v) {g} (known : ∀ x, Growth (f x) g) : Growth (select i f) g :=
  branch_growth i (known false) (known false) (known true)

theorem columnPoly {v} (r : Layout v) (sub : Bool) : Poly (column r sub) :=
  poly_seq (selectPoly _ _ (fun _ => selectPoly _ _ (fun _ => selectPoly _ _
    (fun _ => poly_seq (push_poly _ _) (bit_poly _ _))))) (poly_seq (tail_poly _) (tail_poly _))

theorem columnGrowth {v} (r : Layout v) (sub : Bool) : Growth (column r sub) 1 :=
  growth_seq (selectGrowth _ _ (g:=1) (fun _ => selectGrowth _ _ (fun _ => selectGrowth _ _
    (fun _ => growth_seq (push_growth _ _) (bit_stable _ _))))) (growth_seq (tail_stable _) (tail_stable _))

theorem polynomial {v} (r : Layout v) (sub : Bool) : Poly (program r sub) :=
  poly_seq (poly_seq (clear_poly _) (poly_seq (bit_poly _ _) (poly_seq (assign_poly _ _) poly_skip)))
    (poly_seq (times_poly _ _ _ (columnPoly r sub) (columnGrowth r sub))
      (poly_seq (clear_poly _) (move_poly _ _ _)))

theorem selectRun {v} (i : Fin v) (f : Bool→Block v) (s : Store v) (x : Bool) (tail : List Bool)
    (h : s i=x::tail) : (select i f).proc.result s=(f x).proc.result s := by
  cases x <;> simp [select,branch,h,Proc.choose]

theorem columnRun {v} (r : Layout v) (sub : Bool) (s : Store v) (a y c : Bool) (xs ys : List Bool)
    (x : s (sx r)=a::xs) (b : s (sy r)=y::ys) (cin : s (carry r)=[c]) :
    let z := (column r sub).proc.result s
    z (sx r)=xs ∧ z (sy r)=ys ∧ z (carry r)=[bitCarry a (y ^^ sub) c] ∧
      z (rev r)=bitSum a (y ^^ sub) c::s (rev r) := by
  simp only [column,seq,Proc.seq_result,selectRun _ _ _ a xs x,selectRun _ _ _ y ys b,selectRun _ _ _ c [] cin]
  simp (disch := decide) [storeBit,seq,Block.tail,push,clear,x,b,sx,sy,carry,rev]

def operands (sub : Bool) (ps : List (Bool × Bool)) := ps.map (fun p => (p.1,p.2 ^^ sub))

theorem accumulate {v} (r : Layout v) (sub : Bool) (ps : List (Bool×Bool)) (c : Bool) (s : Store v)
    (left : s (sx r)=ps.map Prod.fst) (right : s (sy r)=ps.map Prod.snd)
    (ctrl : s (count r)=ps.map Prod.fst) (cin : s (carry r)=[c]) :
    let ans := addPairs (operands sub ps) c
    let t := (columns r sub).proc.result s
    t (rev r)=(ans.1.map Prod.snd).reverse++s (rev r) ∧ t (carry r)=[ans.2] := by
  dsimp only
  induction ps generalizing c s with
  | nil =>
    have h := Proc.repeat_empty (count r) (column r sub).proc ((column r sub).frame _ (counterSafe r sub)) s (by simpa using ctrl)
    change (columns r sub).proc.result s=s ∧ _ at h
    simp [h.1,operands,addPairs,cin]
  | cons p ps ih =>
    obtain ⟨x,y⟩ := p
    let a := Function.update s (count r) (ps.map Prod.fst)
    let z := (column r sub).proc.result a
    have h := Proc.repeat_step (count r) (column r sub).proc ((column r sub).frame _ (counterSafe r sub))
      s x (ps.map Prod.fst) (by simpa using ctrl)
    change (columns r sub).proc.result s=(columns r sub).proc.result z ∧ _ at h
    have ax : a (sx r)=x::ps.map Prod.fst := by simpa (disch := decide) [a,sx,count] using left
    have ay : a (sy r)=y::ps.map Prod.snd := by simpa (disch := decide) [a,sy,count] using right
    have ac : a (carry r)=[c] := by simpa (disch := decide) [a,carry,count] using cin
    have ar : a (rev r)=s (rev r) := by simp (disch := decide) [a,rev,count]
    obtain ⟨zx,zy,zc,zr⟩ := columnRun r sub a x y c _ _ ax ay ac
    have counter : z (count r)=ps.map Prod.fst :=
      ((column r sub).frame _ (counterSafe r sub) a).trans (by simp [a])
    obtain ⟨digits,last⟩ := ih _ z zx zy counter zc
    rw [h.1,digits,last]
    change z (rev r)=_ at zr
    simp [operands,addPairs,zr,ar,List.append_assoc]

theorem run {v} (r : Layout v) (sub : Bool) (ps : List (Bool×Bool)) (s : Store v)
    (left : s (sx r)=ps.map Prod.fst) (right : s (sy r)=ps.map Prod.snd) :
    (program r sub).proc.result s (dst r)=((addPairs (operands sub ps) sub).1.map Prod.snd) := by
  let a := (setup r sub).proc.result s
  have init (j : Fin v) : a j = Function.update (Function.update (Function.update s (rev r) []) (carry r) [sub])
    (count r) (s (sx r)) j := by
    simp (disch := decide) [a,setup,series,seq,skip,storeBit,clear,push,assign,sx,rev,carry,count]
  have ax : a (sx r)=ps.map Prod.fst := by rw [init]; simpa (disch := decide) [sx,count,carry,rev] using left
  have ay : a (sy r)=ps.map Prod.snd := by rw [init]; simpa (disch := decide) [sy,count,carry,rev] using right
  have ct : a (count r)=ps.map Prod.fst := by rw [init]; simpa using left
  have ci : a (carry r)=[sub] := by rw [init]; simp (disch := decide) [carry,count]
  have emp : a (rev r)=[] := by rw [init]; simp (disch := decide) [rev,count,carry]
  let z := (columns r sub).proc.result a
  have out := (accumulate r sub ps sub a ax ay ct ci).1
  change z (rev r)=_ at out
  simp only [emp,List.append_nil] at out
  change (finish r).proc.result z (dst r)=_
  simp (disch := decide) [finish,seq,clear,moveRev,transfer,rev,dst,out]

end Ssc.WordArithmetic


