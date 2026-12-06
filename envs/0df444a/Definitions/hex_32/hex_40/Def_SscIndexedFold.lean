-- Prove2me | Definitions.hex_32.hex_40.Def_SscIndexedFold
-- name    : SscIndexedFold
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:02:17.211522+00:00
-- url     : https://prove2.me/theorems/3240d59f-a726-5695-97ad-831ced7463e2
-- title:
--   Bounded indexed concatenation
-- statement:
--   A polynomial-time routine evaluates a fixed program on each index and concatenates its output, truncating only at the stated field width.

import Definitions.hex_1a.hex_4e.Def_SscWordProcedureField
import Definitions.hex_0b.hex_23.Def_SscWordLimit

namespace Ssc.WordCode.IndexedFold

open WordProcedure Resources

set_option maxRecDepth 4096

def chunk {w} (p : Operation w 3) (x y : List Bool) (span i : ℕ) :=
  (p.eval ![List.replicate i true,x,y]).take span

def emitted {w} (p : Operation w 3) (x y : List Bool) (span : ℕ) : ℕ→List Bool
  | 0 => []
  | n+1 => chunk p x y span n++emitted p x y span n

private def normalized {w} (p : Operation w 3) : Operation w 3 where
  input := p.input
  output := p.output
  body := p.body
  eval s := p.eval ![s 0,s 1,s 2]
  polynomial := p.polynomial
  correct s := (p.correct s).trans (congrArg p.eval (by funext i; fin_cases i <;> rfl))

def step {w} (room : 9≤w) (p : Operation w 3) : WordProcedure.Command 6 w := WordProcedure.sequence [
  call (normalized p) 5 ![3,0,1],call (WordLimit.takePrefix.place (Fin.castLEEmb room)) 5 ![5,2],
  appendTo 4 5,clearAt 5]

theorem advanced {w} (room : 9≤w) (p : Operation w 3) (s : Store 6) :
    (step room p).eval s= ![s 0,s 1,s 2,s 3,s 4++(p.eval ![s 3,s 0,s 1]).take (s 2).length,[]] := by
  funext i; fin_cases i <;> simp (disch := decide) [step,normalized,Operation.place,WordLimit.takePrefix,operation,Function.update_of_ne]

def loop {w} (room : 9≤w) (p : Operation w 3) := countedFields 3 2 (by decide : (2:Fin 6)≠3) (step room p)
  (fun s=>congrFun (advanced room p s) 3) (fun s=>congrFun (advanced room p s) 2) 1 (by
    intro B s big fit j
    rw [advanced]; fin_cases j
    · exact (fit 0).trans (Nat.le_add_right ..)
    · exact (fit 1).trans (Nat.le_add_right ..)
    · exact (fit 2).trans (Nat.le_add_right ..)
    · exact (fit 3).trans (Nat.le_add_right ..)
    · simp; have := fit 4; omega
    · exact Nat.zero_le _)

private theorem completed {w} (room : 9≤w) (p : Operation w 3) (n : ℕ) (s : Store 6) :
    iterate 3 (step room p).eval (List.replicate n true) s 4=s 4++emitted p (s 0) (s 1) (s 2).length n := by
  induction n generalizing s with
  | zero => simp [iterate,emitted]
  | succ n ih =>
    rw [List.replicate_succ]
    let a := Function.update s (3:Fin 6) (List.replicate n true)
    let t := (step room p).eval a
    change iterate 3 (step room p).eval (List.replicate n true) t 4=_
    rw [ih t]
    have eq := advanced room p a
    have x : t 0=s 0 := congrFun eq 0
    have y : t 1=s 1 := congrFun eq 1
    have size : t 2=s 2 := congrFun eq 2
    have acc : t 4=s 4++chunk p (s 0) (s 1) (s 2).length n := congrFun eq 4
    rw [x,y,size,acc,emitted,List.append_assoc]

private theorem ones (n : ℕ) : BinaryWord.copies [true] n=List.replicate n true := by
  induction n with
  | zero => rfl
  | succ n ih => simp [BinaryWord.copies_succ,ih,List.replicate_succ]

def setup {w} (room : 9≤w) : WordProcedure.Command 6 w := WordProcedure.sequence [
  clearAt 4,bitAt 5 true,call ((binary BinaryWord.broadcast).place (Fin.castLEEmb (by omega : 5≤w))) 3 ![5,3]]

def collect {w} (room : 9≤w) (p : Operation w 3) : Operation (6+w) 4 :=
  operation ((setup room).thenDo (loop room p)) (Fin.castAddEmb 2) 4
    (fun a=>emitted p (a 0) (a 1) (a 2).length (a 3).length) (by
      intro s
      let t := (setup room).eval s
      have fields : t= ![s 0,s 1,s 2,List.replicate (s 3).length true,[],[true]] := by
        funext j; fin_cases j <;> simp (disch := decide) [t,setup,Operation.place,binary,BinaryWord.broadcast,ones,Function.update_of_ne]
      have code : t 3=List.replicate (s 3).length true := congrFun fields 3
      change iterate 3 (step room p).eval (t 3) t 4=_
      rw [code,completed,fields]; rfl)

theorem length {w} (p : Operation w 3) (x y : List Bool) (span : ℕ) (cost : ℕ→ℕ) (n : ℕ)
    (exact_ : ∀i<n,(p.eval ![List.replicate i true,x,y]).length=cost i) (cap : ∀i<n,cost i≤span) :
    (emitted p x y span n).length=(Finset.range n).sum cost := by
  induction n with
  | zero => simp [emitted]
  | succ n ih =>
    have rest := ih (fun i h=>exact_ i (by omega)) (fun i h=>cap i (by omega))
    rw [emitted,List.length_append,chunk,List.length_take,exact_ _ (by omega),min_eq_right (cap n (by omega)),rest,Finset.sum_range_succ,Nat.add_comm]

end Ssc.WordCode.IndexedFold


