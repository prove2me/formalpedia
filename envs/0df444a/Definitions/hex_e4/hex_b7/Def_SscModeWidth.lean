-- Prove2me | Definitions.hex_e4.hex_b7.Def_SscModeWidth
-- name    : SscModeWidth
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:04:40.403414+00:00
-- url     : https://prove2.me/theorems/e4b78c37-68cc-5c0b-9e65-6699aff772d5
-- title:
--   Compute the mode width
-- statement:
--   Repeated halving measures the shortest binary digit width needed for the modes.

import Definitions.hex_1f.hex_14.Def_SscParsingPrimitives
import Mathlib.Data.Nat.Log

namespace Ssc.WordCode.ModeWidth

open Block Resources

def toggle (full : Bool) : Block 4 := if full then seq (push 1 true) (storeBit 2 false) else storeBit 2 true
def step : Block 4 := WordArithmetic.select 2 toggle
def pairs : Block 4 := times 0 step
def half : Block 4 := series [clear 1,storeBit 2 false,pairs,moveRev 1 0,clear 2]

def count : ℕ→Bool→ℕ
  | 0,_ => 0
  | n+1,c => count n (!c)+(if c then 1 else 0)

theorem countValue (n : ℕ) (c : Bool) : count n c=(n+(if c then 1 else 0))/2 := by
  induction n generalizing c with
  | zero => cases c <;> rfl
  | succ n ih => cases c <;> simp [count,ih] <;> omega

theorem digits (xs : List Bool) (s : Store 4) (c : Bool) (input : s 0=xs) (flag : s 2=[c]) :
    pairs.proc.result s 0=[] ∧ pairs.proc.result s 1=List.replicate (count xs.length c) true++s 1 := by
  have safe : (0:Fin 4)∉step.writes := by decide
  induction xs generalizing s c with
  | nil =>
    have h := (Proc.repeat_empty 0 _ (step.frame 0 safe) s input).1
    change pairs.proc.result s=s at h
    simp [h,input,count]
  | cons b xs ih =>
    let a := Function.update s (0:Fin 4) xs
    let t := step.proc.result a
    have rep := (Proc.repeat_step 0 _ (step.frame 0 safe) s b xs input).1
    change pairs.proc.result s=pairs.proc.result t at rep
    have f : a 2=[c] := (Function.update_of_ne (by decide : (2:Fin 4)≠0) _ _).trans flag
    have chosen := WordArithmetic.selectRun (2:Fin 4) toggle a c [] f
    change t=(toggle c).proc.result a at chosen
    have next : t 2=[!c] := by rw [chosen]; cases c <;> simp [toggle,seq,storeBit,clear,push]
    have val : t 1=(if c then [true] else [])++s 1 := by
      rw [chosen]; cases c <;> simp (disch := decide) [toggle,seq,storeBit,clear,push,Function.update_of_ne,a]
    have raw : t 0=xs := (step.frame 0 safe a).trans (Function.update_self (0:Fin 4) xs s)
    obtain ⟨z,num⟩ := ih t (!c) raw next
    rw [rep]
    refine ⟨z,?_⟩
    rw [num,val]; cases c <;> simp [count,List.replicate_succ',List.append_assoc]

theorem halfRun (s : Store 4) : half.proc.result s 0=List.replicate ((s 0).length/2) true ∧
    half.proc.result s 1=[] ∧ half.proc.result s 2=[] ∧ half.proc.result s 3=s 3 := by
  let a := (storeBit (2:Fin 4) false).proc.result ((clear 1).proc.result s)
  have r : a 0=s 0 := by simp (disch := decide) [a,storeBit,seq,clear,push,Function.update_of_ne]
  have c : a 2=[false] := by simp [a,storeBit,seq,clear,push]
  have e : a 1=[] := by simp (disch := decide) [a,storeBit,seq,clear,push,Function.update_of_ne]
  let b := pairs.proc.result a
  obtain ⟨z,num⟩ := digits (s 0) a false r c
  have zn : b 0=[] := z
  have digits_ : b 1=List.replicate ((s 0).length/2) true := by simpa only [countValue,Bool.false_eq_true,if_false,Nat.add_zero,e,List.append_nil] using num
  refine ⟨?_,?_,?_,half.frame 3 (by decide) s⟩
  · change (clear (2:Fin 4)).proc.result ((moveRev 1 0).proc.result b) 0=_
    simp (disch := decide) [clear,moveRev,transfer,zn,digits_,Function.update_of_ne]
  · change (clear (2:Fin 4)).proc.result ((moveRev 1 0).proc.result b) 1=_
    simp (disch := decide) [clear,moveRev,transfer,Function.update_of_ne]
  · rfl

theorem halfStable : Stable half := by
  intro n s hn fit j; obtain ⟨a,b,c,d⟩ := halfRun s; fin_cases j
  · change (half.proc.result s 0).length≤n+0; rw [a,List.length_replicate]; exact (Nat.div_le_self _ _).trans (fit 0)
  · simp [b]
  · simp [c]
  · change (half.proc.result s 3).length≤n+0; rw [d]; exact fit 3

theorem halfPoly : Poly half := by
  have pol (c : Bool) : Poly (toggle c) := by cases c <;> first | exact bit_poly _ _ | exact poly_seq (push_poly _ _) (bit_poly _ _)
  have gr (c : Bool) : Growth (toggle c) 1 := by
    cases c
    · intro n s hn h; exact fits_mono (bit_stable (2:Fin 4) true n s hn h) (by omega)
    · exact growth_seq (push_growth _ _) (bit_stable _ _)
  have loopP := times_poly (0:Fin 4) step (by decide) (WordArithmetic.selectPoly 2 toggle pol) (WordArithmetic.selectGrowth 2 toggle gr)
  exact poly_seq (clear_poly _) (poly_seq (bit_poly _ _) (poly_seq loopP (poly_seq (move_poly _ _ _) (poly_seq (clear_poly _) poly_skip))))

def body : Block 4 := seq half (push 3 false)
def measure (s : Store 4) := (s 0).length

theorem afterStep (s : Store 4) : measure (body.proc.result s)=measure s/2 ∧ body.proc.result s 3=false::s 3 ∧
    body.proc.result s 1=[] ∧ body.proc.result s 2=[] := by
  obtain ⟨a,b,c,d⟩ := halfRun s
  simp (disch := decide) [measure,body,seq,push,Function.update_of_ne,a,b,c,d]

theorem decreases (s : Store 4) (run : s 0≠[]) : measure (body.proc.result s)<measure s := by
  rw [(afterStep s).1]; apply Nat.div_lt_self (List.length_pos_iff.mpr run) (by decide)

def loop : Block 4 := ⟨Proc.whileNonempty 0 body.proc measure decreases,body.writes,fun j h=>Proc.keeps_while (body.frame j h)⟩
def program : Block 4 := series [clear 1,clear 2,clear 3,loop]

theorem polynomial : Poly program := by
  have p : Poly loop := poly_while 0 body measure decreases 1 1 (poly_seq halfPoly (push_poly _ _))
    (growth_seq halfStable (push_growth _ _)) (fun n s _ fit=>by simpa only [measure,Nat.one_mul] using fit 0)
  exact poly_seq (clear_poly _) (poly_seq (clear_poly _) (poly_seq (clear_poly _) (poly_seq p poly_skip)))

theorem logStep (n : ℕ) (pos : 0<n) : Nat.clog 2 (n+1)=Nat.clog 2 (n/2+1)+1 := by
  rw [Nat.clog_of_one_lt (by decide : 1<2) (by omega : 1<n+1)]
  congr 2; omega

private theorem walk (n : ℕ) (s : Store 4) (len : measure s=n) (a : s 1=[]) (b : s 2=[]) :
    loop.proc.result s 0=[] ∧ loop.proc.result s 1=[] ∧ loop.proc.result s 2=[] ∧
      loop.proc.result s 3=List.replicate (Nat.clog 2 (n+1)) false++s 3 := by
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases zero : n=0
    · have nil_ : s 0=[] := List.length_eq_zero_iff.mp (len.trans zero)
      have e := (Proc.while_empty 0 body.proc measure decreases s nil_).1
      change loop.proc.result s=s at e
      simp [e,nil_,a,b,zero]
    · have ne : s 0≠[] := by intro h; apply zero; simpa [measure,h] using len.symm
      let t := body.proc.result s
      have e := (Proc.while_step 0 body.proc measure decreases s ne).1
      change loop.proc.result s=loop.proc.result t at e
      obtain ⟨rank,val,x,y⟩ := afterStep s
      have smaller : n/2<n := Nat.div_lt_self (by omega) (by decide)
      obtain ⟨h0,h1,h2,h3⟩ := ih _ smaller t (by simpa only [len] using rank) x y
      rw [e]; refine ⟨h0,h1,h2,?_⟩
      change t 3=false::s 3 at val
      rw [h3,val,logStep n (by omega),List.replicate_succ']; simp [List.append_assoc]

theorem run (s : Store 4) : program.proc.result s 0=[] ∧ program.proc.result s 1=[] ∧ program.proc.result s 2=[] ∧
    program.proc.result s 3=List.replicate (Nat.clog 2 ((s 0).length+1)) false := by
  let a := (clear (3:Fin 4)).proc.result ((clear 2).proc.result ((clear 1).proc.result s))
  have raw : measure a=(s 0).length := by simp (disch := decide) [a,measure,clear,Function.update_of_ne]
  have w (j : Fin 4) (h : j=1 ∨ j=2 ∨ j=3) : a j=[] := by rcases h with rfl|rfl|rfl <;> simp (disch := decide) [a,clear,Function.update_of_ne]
  have result := walk (s 0).length a raw (w 1 (by decide)) (w 2 (by decide))
  change loop.proc.result a 0=[] ∧ loop.proc.result a 1=[] ∧ loop.proc.result a 2=[] ∧ loop.proc.result a 3=_
  simpa only [w 3 (by decide),List.append_nil] using result

theorem stable : Stable program := by
  intro n s hn fit j; obtain ⟨a,b,c,d⟩ := run s; fin_cases j
  · simp [a]
  · simp [b]
  · simp [c]
  · change (program.proc.result s 3).length≤n+0
    rw [d,List.length_replicate]
    exact (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n:=(s 0).length))).trans (fit 0)

end Ssc.WordCode.ModeWidth


