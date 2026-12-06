-- Prove2me | Definitions.hex_f7.hex_65.Def_SscModePicker
-- name    : SscModePicker
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:37.611126+00:00
-- url     : https://prove2.me/theorems/f7656523-59b4-5556-8e01-72156ffcfe84
-- title:
--   Selecting a term of a dense mode vector
-- statement:
--   The reader consumes all fixed-width entries while retaining the selected term or its constant fallback.

import Definitions.hex_08.hex_36.Def_SscWordChunk
import Definitions.hex_d8.hex_67.Def_SscWordAllocation

namespace Ssc.WordCode.ModePicker

open Block Resources

/-- Mode zero keeps the supplied constant. Mode j+1 selects entry j of a dense vector. -/
def choose {A : Type} : List A→ℕ→A→A
  | [],_,old => old
  | x::xs,n,old => choose xs (n-1) (if n=1 then x else old)

@[simp] theorem chooseZero {A} (xs : List A) (a : A) : choose xs 0 a=a := by induction xs <;> simp_all [choose]

theorem chooseIndex {A} (xs : List A) (n : ℕ) (old : A) : choose xs (n+1) old=xs[n]?.getD old := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih => cases n with
    | zero => simp [choose]
    | succ n => simp [choose,ih]

def slots : Fin 5 ↪ Fin 8 := ⟨![0,1,5,6,7],by decide⟩
def load := Allocation.place slots WordChunk.program
def advance : Block 8 := seq (Block.tail 2) (branch 2 (assign 4 5) skip skip)
def arm : Block 8 := branch 2 skip advance advance
def step : Block 8 := seq load arm
def program : Block 8 := times 3 step

theorem stable : Stable program := by
  have m : Stable advance := growth_seq (tail_stable _) (branch_growth _ (assign_stable _ _) stable_skip stable_skip)
  exact times_stable 3 step (by decide) (growth_seq (Allocation.growth slots WordChunk.stable) (branch_growth 2 stable_skip m m))

theorem polynomial : Poly program := by
  have m : Poly advance := poly_seq (tail_poly _) (branch_poly _ (assign_poly _ _) poly_skip poly_skip)
  have stable_ : Stable advance := growth_seq (tail_stable _) (branch_growth _ (assign_stable _ _) stable_skip stable_skip)
  exact times_poly 3 step (by decide)
    (poly_seq (Allocation.polynomial slots WordChunk.polynomial) (branch_poly 2 poly_skip m m))
    (growth_seq (Allocation.growth slots WordChunk.stable) (branch_growth 2 stable_skip stable_ stable_))

private theorem armResult (s : Store 8) :
    (arm.proc.result s 2).length=(s 2).length-1 ∧ arm.proc.result s 4=(if (s 2).length=1 then s 5 else s 4) := by
  cases h : s 2 with
  | nil => simp [arm,branch,Proc.choose,skip,h]
  | cons b xs => cases xs with
    | nil => cases b <;> simp (disch := decide) [arm,advance,branch,Proc.choose,seq,Block.tail,assign,h,Function.update_of_ne]
    | cons c cs => cases b <;> cases c <;> simp (disch := decide) [arm,advance,branch,Proc.choose,seq,Block.tail,skip,h,Function.update_of_ne]

theorem single (s : Store 8) (x rest : List Bool) (raw : s 0=x++rest) (width : x.length=(s 1).length) :
    let t := step.proc.result s
    t 0=rest ∧ t 1=s 1 ∧ (t 2).length=(s 2).length-1 ∧ t 4=(if (s 2).length=1 then x else s 4) := by
  let a := load.proc.result s
  have h := WordChunk.run (s ∘ slots)
  have at_ (j : Fin 5) : a (slots j)=WordChunk.program.proc.result (s ∘ slots) j := Allocation.atPort _ _ _ _
  have rem_ := (at_ 0).trans h.2.1
  have data := (at_ 2).trans h.1
  change a 0=(s 0).drop (s 1).length at rem_
  change a 5=WordChunk.padded (s 1).length (s 0) at data
  rw [raw,←width,List.drop_append_length] at rem_
  rw [raw,←width,WordChunk.readPrefix] at data
  have idx : a 2=s 2 := load.frame 2 (by decide) s
  have initial : a 4=s 4 := load.frame 4 (by decide) s
  have ⟨n,value⟩ := armResult a
  refine ⟨(arm.frame 0 (by decide) a).trans rem_,step.frame 1 (by decide) s,?_,?_⟩
  · change (arm.proc.result a 2).length=_
    simpa only [idx] using n
  · change arm.proc.result a 4=_
    simpa only [idx,data,initial] using value

theorem run (xs : List (List Bool)) (rest : List Bool) (s : Store 8) (raw : s 0=xs.flatten++rest)
    (count : (s 3).length=xs.length) (fixed : ∀x∈xs,x.length=(s 1).length) :
    program.proc.result s 0=rest ∧ program.proc.result s 4=choose xs (s 2).length (s 4) := by
  have safe : (3:Fin 8)∉step.writes := by decide
  induction xs generalizing s with
  | nil =>
    have h := (Proc.repeat_empty 3 step.proc (step.frame 3 safe) s (List.length_eq_zero_iff.mp count)).1
    change program.proc.result s=s at h
    simpa [h,choose] using raw
  | cons x xs ih =>
    obtain ⟨b,bs,e⟩ := List.exists_cons_of_ne_nil (l:=s 3) (by intro e; simp [e] at count)
    let a := Function.update s (3:Fin 8) bs
    let t := step.proc.result a
    have h := (Proc.repeat_step 3 step.proc (step.frame 3 safe) s b bs e).1
    change program.proc.result s=program.proc.result t at h
    have same (j : Fin 8) (hj : j≠3) : a j=s j := Function.update_of_ne hj ..
    have input : a 0=x++(xs.flatten++rest) := by rw [same 0 (by decide),raw,List.flatten_cons,List.append_assoc]
    have sz : x.length=(a 1).length := by rw [same 1 (by decide)]; exact fixed x (by simp)
    obtain ⟨r,w,n,out⟩ := single a x (xs.flatten++rest) input sz
    have cnt : t 3=bs := (step.frame 3 safe a).trans (Function.update_self ..)
    have len : (t 3).length=xs.length := by rw [cnt]; simpa [e] using count
    have wt : t 1=s 1 := w.trans (same 1 (by decide))
    have f (y) (hy : y∈xs) : y.length=(t 1).length := by rw [wt]; exact fixed y (by simp [hy])
    obtain ⟨tail,res⟩ := ih t r len f
    change (t 2).length=(a 2).length-1 at n
    change t 4=(if (a 2).length=1 then x else a 4) at out
    rw [h]
    exact ⟨tail,by simpa (disch := decide) [choose,n,out,same] using res⟩

end Ssc.WordCode.ModePicker


