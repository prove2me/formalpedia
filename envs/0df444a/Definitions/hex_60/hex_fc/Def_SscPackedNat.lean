-- Prove2me | Definitions.hex_60.hex_fc.Def_SscPackedNat
-- name    : SscPackedNat
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:11.272334+00:00
-- url     : https://prove2.me/theorems/60fcadac-ff54-5828-af53-f64bbf05c76d
-- title:
--   Reading a unary field from a packed record
-- statement:
--   The finite program reads the prefix of ones and its delimiter, returns the unary value, and leaves the following fields on the input register.

import Definitions.hex_2b.hex_f0.Def_SscLoopResources
import Definitions.hex_a3.hex_49.Def_SscUnaryResources

namespace Ssc.WordCode.PackedNat

open Block Resources

/-- Split the unary prefix ending at the first zero bit. On unfinished input the reader
consumes the remaining ones and leaves an empty suffix. -/
def split : List Bool → ℕ × List Bool
  | [] => (0,[])
  | false::xs => (0,xs)
  | true::xs => let v := split xs; (v.1+1,v.2)

theorem splitCode (n : ℕ) (rest : List Bool) :
    split (List.replicate n true++false::rest)=(n,rest) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,split,ih]

theorem size (xs : List Bool) : (split xs).1≤xs.length ∧ (split xs).2.length≤xs.length := by
  induction xs with
  | nil => decide
  | cons b xs ih => cases b <;> simp [split] <;> omega

def body : Block 3 := branch 0 (clear 2) (seq (Block.tail 0) (clear 2)) (seq (Block.tail 0) (push 1 true))

def measure (s : Store 3) := (s 0).length+(s 2).length

theorem less (s : Store 3) (go : s 2≠[]) : measure (body.proc.result s)<measure s := by
  have pos : 0<(s 2).length := List.length_pos_iff.mpr go
  cases h : s 0 with
  | nil => simp (disch := decide) [measure,body,branch,Proc.choose,h,clear,Function.update_of_ne]; omega
  | cons b bs => cases b <;> simp (disch := decide) [measure,body,branch,Proc.choose,h,seq,Block.tail,clear,push,Function.update_of_ne] <;> omega

def loop : Block 3 :=
  ⟨Proc.whileNonempty 2 body.proc measure less,body.writes,fun j h => Proc.keeps_while (body.frame j h)⟩

def program : Block 3 := seq (clear 1) (seq (storeBit 2 true) loop)

theorem polynomial : Poly program := by
  have step : Poly body := branch_poly 0 (clear_poly _) (poly_seq (tail_poly _) (clear_poly _)) (poly_seq (tail_poly _) (push_poly _ _))
  have stepSize : Growth body 1 := by
    apply branch_growth
    · intro n s hn fit; exact fits_mono (clear_stable 2 n s hn fit) (by omega)
    · intro n s hn fit; exact fits_mono (growth_seq (tail_stable (0:Fin 3)) (clear_stable 2) n s hn fit) (by omega)
    · exact growth_seq (tail_stable _) (push_growth _ _)
  apply poly_seq (clear_poly _) (poly_seq (bit_poly _ _) ?_)
  exact poly_while 2 body measure less 1 2 step stepSize (by intro n s _ fit; dsimp [measure]; have := fit 0; have := fit 2; omega)

private theorem drain (xs : List Bool) (s : Store 3) (input : s 0=xs) (flag : s 2=[true]) :
    let t := loop.proc.result s
    t 0=(split xs).2 ∧ t 1=List.replicate (split xs).1 true++s 1 ∧ t 2=[] := by
  dsimp only
  have rest := (Proc.while_step 2 body.proc measure less s (by simp [flag])).1
  change loop.proc.result s=loop.proc.result (body.proc.result s) at rest
  induction xs generalizing s with
  | nil =>
    let t := body.proc.result s
    have done_ : t 2=[] := by simp [t,body,branch,Proc.choose,input,clear]
    have last := (Proc.while_empty 2 body.proc measure less t done_).1
    change loop.proc.result t=t at last
    rw [rest,last]
    simp (disch := decide) [t,body,branch,Proc.choose,input,clear,split,Function.update_of_ne]
  | cons b xs ih =>
    let t := body.proc.result s
    cases b with
    | false =>
      have done_ : t 2=[] := by simp [t,body,branch,Proc.choose,input,seq,clear]
      have last := (Proc.while_empty 2 body.proc measure less t done_).1
      change loop.proc.result t=t at last
      rw [rest,last]
      simp (disch := decide) [t,body,branch,Proc.choose,input,seq,clear,Block.tail,split,Function.update_of_ne]
    | true =>
      have inp : t 0=xs := by simp (disch := decide) [t,body,branch,Proc.choose,input,seq,Block.tail,push,Function.update_of_ne]
      have fl : t 2=[true] := by simp (disch := decide) [t,body,branch,Proc.choose,input,seq,Block.tail,push,Function.update_of_ne,flag]
      have dest : t 1=true::s 1 := by simp (disch := decide) [t,body,branch,Proc.choose,input,seq,Block.tail,push,Function.update_of_ne]
      have more := (Proc.while_step 2 body.proc measure less t (by simp [fl])).1
      obtain ⟨a,b,c⟩ := ih t inp fl more
      rw [rest]
      exact ⟨a,by simpa [split,dest,List.replicate_succ',List.append_assoc] using b,c⟩

theorem run (s : Store 3) :
    let t := program.proc.result s
    t 0=(split (s 0)).2 ∧ t 1=List.replicate (split (s 0)).1 true ∧ t 2=[] := by
  let a := (storeBit (2:Fin 3) true).proc.result ((clear 1).proc.result s)
  have raw : a 0=s 0 := by simp (disch := decide) [a,storeBit,seq,clear,push,Function.update_of_ne]
  have empty : a 1=[] := by simp (disch := decide) [a,storeBit,seq,clear,push,Function.update_of_ne]
  have start : a 2=[true] := by simp [a,storeBit,seq,clear,push]
  simpa only [program,seq,Proc.seq_result,empty,List.append_nil] using drain (s 0) a raw start

theorem stable : Stable program := by
  intro n s hn fit i
  obtain ⟨a,b,c⟩ := run s
  have ⟨words,rest⟩ := size (s 0)
  fin_cases i
  · change (program.proc.result s 0).length≤n+0; rw [a]; exact rest.trans (fit 0)
  · change (program.proc.result s 1).length≤n+0; rw [b,List.length_replicate]; exact words.trans (fit 0)
  · change (program.proc.result s 2).length≤n+0; simp [c]

end Ssc.WordCode.PackedNat


