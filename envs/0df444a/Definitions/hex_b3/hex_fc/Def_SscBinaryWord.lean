-- Prove2me | Definitions.hex_b3.hex_fc.Def_SscBinaryWord
-- name    : SscBinaryWord
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:38.79149+00:00
-- url     : https://prove2.me/theorems/b3fcfcbf-fd81-5d19-8a69-4eaf79d80301
-- title:
--   Polynomial-time operations on packed words
-- statement:
--   The concrete word routines implement copying, concatenation, reversal, fixed-width reads and repetition.

import Definitions.hex_08.hex_36.Def_SscWordChunk
import Definitions.hex_bb.hex_57.Def_SscChunkResources

namespace Ssc.WordCode.BinaryWord

open Block Resources

/-- Two input words on ports 0 and 1 and one output on port 2. The implementation is
a finite program with an instruction bound polynomial in the largest initial word. -/
structure Primitive where
  code : Block 5
  eval : List Bool→List Bool→List Bool
  polynomial : Poly code
  correct (s : Store 5) : code.proc.result s 2=eval (s 0) (s 1)

def copy : Primitive :=
  ⟨assign 2 0,fun x _=>x,assign_poly _ _,by intro s; simp [assign]⟩

def cat : Primitive :=
  ⟨seq (assign 2 0) (append 2 1),(·++·),poly_seq (assign_poly _ _) (append_poly _ _),
    by intro s; simp (disch := decide) [seq,assign,append,Function.update_of_ne]⟩

def rev : Primitive :=
  ⟨seq (clear 2) (moveRev 0 2),fun x _=>x.reverse,poly_seq (clear_poly _) (move_poly _ _ _),
    by intro s; simp (disch := decide) [seq,clear,moveRev,transfer,Function.update_of_ne]⟩

def take : Primitive :=
  ⟨WordChunk.program,fun x w=>WordChunk.padded w.length x,WordChunk.polynomial,fun s=>(WordChunk.run s).1⟩

def drop : Primitive :=
  ⟨seq WordChunk.program (assign 2 0),fun x w => x.drop w.length,poly_seq WordChunk.polynomial (assign_poly _ _),
    by intro s; simpa only [seq,Proc.seq_result,assign,Proc.assign_result,Function.update_self] using (WordChunk.run s).2.1⟩

/-- Concatenate n copies of one field, without any length prefix. -/
def copies (x : List Bool) (n : ℕ) := (List.replicate n x).flatten

theorem copies_succ (x : List Bool) (n : ℕ) : copies x (n+1)=x++copies x n := by simp [copies,List.replicate_succ]

def repeatBody : Block 5 := append 2 0
def repeats : Block 5 := times 4 repeatBody
def repeatProgram : Block 5 := series [clear 2,assign 4 1,repeats]

private theorem repeated (xs : List Bool) (s : Store 5) (count : s 4=xs) :
    repeats.proc.result s 2=s 2++copies (s 0) xs.length := by
  have safe : (4:Fin 5)∉repeatBody.writes := by decide
  induction xs generalizing s with
  | nil =>
    have h := Proc.repeat_empty 4 repeatBody.proc (repeatBody.frame 4 safe) s count
    change repeats.proc.result s=s ∧ _ at h
    simp [h.1,copies]
  | cons b xs ih =>
    let a := Function.update s 4 xs
    let t := repeatBody.proc.result a
    have run_ := Proc.repeat_step 4 repeatBody.proc (repeatBody.frame 4 safe) s b xs count
    change repeats.proc.result s=repeats.proc.result t ∧ _ at run_
    have cnt : t 4=xs := (repeatBody.frame 4 safe a).trans (by simp [a])
    have same : t 0=s 0 := by simp (disch := decide) [t,a,repeatBody,append,Function.update_of_ne]
    have out : t 2=s 2++s 0 := by simp (disch := decide) [t,a,repeatBody,append,Function.update_of_ne]
    rw [run_.1,ih t cnt,same,out,List.length_cons,copies_succ,List.append_assoc]

theorem repPoly : Poly repeatProgram := by
  have growth : ChunkGrowth repeatBody 0 := by
    intro n s _ hs
    apply fits_update (fits_mono hs (by omega))
    simpa using Nat.add_le_add_right (hs 2) (s 0).length
  exact poly_seq (clear_poly _) (poly_seq (assign_poly _ _) (poly_seq
    (poly_count_chunks 4 _ (by decide) 0 (by decide) (repeatBody.frame _ (by decide)) (append_poly _ _) growth) poly_skip))

def broadcast : Primitive where
  code := repeatProgram
  eval x y := copies x y.length
  polynomial := repPoly
  correct s := by
    let a := (assign (4:Fin 5) 1).proc.result ((clear 2).proc.result s)
    have c : a 4=s 1 := by simp (disch := decide) [a,assign,clear,Function.update_of_ne]
    have o : a 2=[] := by simp (disch := decide) [a,assign,clear,Function.update_of_ne]
    have i : a 0=s 0 := by simp (disch := decide) [a,assign,clear,Function.update_of_ne]
    change repeats.proc.result a 2=_
    rw [repeated _ _ c,o,i,List.nil_append]

def zeros : Primitive where
  code := series [assign 1 0,clear 0,push 0 false,repeatProgram]
  eval x _ := List.replicate x.length false
  polynomial := poly_seq (assign_poly _ _) (poly_seq (clear_poly _) (poly_seq (push_poly _ _) (poly_seq repPoly poly_skip)))
  correct s := by
    let t := (push (0:Fin 5) false).proc.result ((clear 0).proc.result ((assign 1 0).proc.result s))
    have a : t 0=[false] := by simp (disch := decide) [t,push,clear,assign,Function.update_of_ne]
    have b : t 1=s 0 := by simp (disch := decide) [t,push,clear,assign,Function.update_of_ne]
    change broadcast.code.proc.result t 2=_
    rw [broadcast.correct]; change copies (t 0) (t 1).length=_
    rw [a,b]
    generalize (s 0).length=n
    induction n with
    | zero => rfl
    | succ n ih => simp [copies_succ,ih,List.replicate_succ]

end Ssc.WordCode.BinaryWord


