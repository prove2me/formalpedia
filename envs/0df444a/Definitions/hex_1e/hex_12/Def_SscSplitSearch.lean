-- Prove2me | Definitions.hex_1e.hex_12.Def_SscSplitSearch
-- name    : SscSplitSearch
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:02:23.306376+00:00
-- url     : https://prove2.me/theorems/1e12b6f5-7482-576c-8f4c-59a332e5d9c4
-- title:
--   Proper splits into two monic factors
-- statement:
--   A polynomial-time program tests all positive-degree splits of one coefficient word.

import Definitions.hex_14.hex_4a.Def_SscFactorWords

namespace Ssc.D1.SplitSearch

open WordCode WordCode.WordProcedure WordCode.Resources BinaryPolynomial

def cut (x w : List Bool) (i : ℕ) :=
  testProduct (WordChunk.padded i x) (x.drop i) w

def firstPart := (binary BinaryWord.take).place (Fin.castAddEmb 8)
def secondPart := (binary BinaryWord.drop).place (Fin.castAddEmb 8)

def pieces : Command 5 13 := sequence [
  call firstPart 3 ![0,2],call secondPart 4 ![0,2],call FactorWords.factor 3 ![3,4,1]]

def atSplit : Operation 18 3 := operation pieces (Fin.castAddEmb 2) 3 (fun s=>[cut (s 0) (s 1) (s 2).length]) (by
  intro s
  simp (disch := decide) [pieces,firstPart,secondPart,FactorWords.factor,operation,binary,Operation.place,BinaryWord.take,BinaryWord.drop,
    cut,Function.comp_def,Function.update_of_ne] <;> rfl)

def step : Command 6 18 := sequence [pushAt 2 false,call atSplit 5 ![0,1,2],branchOn 5 idle (bitAt 4 true)]

def found (x w : List Bool) (i : ℕ) : ℕ→Bool
  | 0 => false
  | n+1 => cut x w (i+1) || found x w (i+1) n
termination_by n=>n

/-- A split is considered only if both factors have positive degree. -/
def existsSplit (x w : List Bool) := found x w 0 (x.length-1)

private def answer (b : Bool) (old : List Bool) := if b then [true] else old

private theorem projected (s : Store 6) :
    let v := cut (s 0) (s 1) ((s 2).length+1)
    step.eval s=Function.update (Function.update (Function.update s 2 (false::s 2)) 5 [v]) 4 (answer v (s 4)) := by
  let h := cut (s 0) (s 1) ((s 2).length+1)
  change step.eval s=Function.update (Function.update (Function.update s 2 (false::s 2)) 5 [h]) 4 (answer h (s 4))
  simp only [step,seq_cons,seq_nil,branch_eval,call_eval,pushAt_eval,bitAt_eval,idle_eval,Function.update_self]
  rw [show atSplit.eval (Function.update s 2 (false::s 2) ∘ ![0,1,2])=[h] from rfl]
  change (if ([h].headD false) then _ else _)=_
  cases v : h with
  | true => simp [answer]
  | false =>
    funext j
    by_cases eq : j=4
    · subst j; simp (disch := decide) [answer,Function.update_of_ne]
    · simp only [Function.update_of_ne eq]; rfl

private theorem preserve (s : Store 6) : step.eval s 3=s 3 := by
  rw [projected]; simp (disch := decide) [Function.update_of_ne]

private theorem growth (B : ℕ) (s : Store 6) (big : 2≤B) (fits : Fits s B) : Fits (step.eval s) (B+1) := by
  rw [projected]
  apply fits_update
  · apply fits_update
    · exact fits_update (fits_mono fits (by omega)) _ _ (by simpa using fits 2)
    · simp
  · unfold answer; split <;> first | simp | exact (fits _).trans (by omega)

def search : Command 6 18 := sequence [clearAt 2,copyTo 3 0,tailAt 3,bitAt 4 false,counted 3 step preserve 1 growth]

private theorem walk (xs : List Bool) (s : Store 6) (old : Bool) (flag : s 4=[old]) :
    iterate 3 step.eval xs s 4=[old || found (s 0) (s 1) (s 2).length xs.length] := by
  induction xs generalizing s old with
  | nil => simpa [iterate,found] using flag
  | cons b xs ih =>
    let a := Function.update s (3:Fin 6) xs
    let t := step.eval a
    let hit := cut (s 0) (s 1) ((s 2).length+1)
    have f : t 4=[old || hit] := by
      change step.eval a 4=[old || hit]
      rw [projected,Function.update_self]
      have v : cut (a 0) (a 1) ((a 2).length+1)=hit := by simp (disch := decide) [a,hit,Function.update_of_ne]
      rw [v]; cases hit <;> simp (disch := decide) [answer,a,flag,Function.update_of_ne]
    have unchanged (j : Fin 6) (a2 : j≠2) (a3 : j≠3) (a4 : j≠4) (a5 : j≠5) : t j=s j := by
      simp [t,projected,a,Function.update_of_ne,a2,a3,a4,a5]
    have grow : (t 2).length=(s 2).length+1 := by simp (disch := decide) [t,projected,a,Function.update_of_ne]
    change iterate 3 step.eval xs t 4=_
    rw [ih t _ f,unchanged 0 (by decide) (by decide) (by decide) (by decide),
      unchanged 1 (by decide) (by decide) (by decide) (by decide),grow,List.length_cons,found]
    simp [hit,Bool.or_assoc]

def predicate : Operation 24 2 := operation search (Fin.castAddEmb 4) 4 (fun s=>[existsSplit (s 0) (s 1)]) (by
  intro s
  let a := (sequence (w:=18) [clearAt (2:Fin 6),copyTo 3 0,tailAt 3,bitAt 4 false]).eval s
  change iterate 3 step.eval (a 3) a 4=[existsSplit (s 0) (s 1)]
  have f : a 4=[false] := by simp [a]
  rw [walk _ _ false f]
  simp (disch := decide) [a,existsSplit,Function.update_of_ne])

theorem witness (x w : List Bool) (i n : ℕ) :
    found x w i n=true ↔ ∃ j,i<j ∧ j ≤ i+n ∧ cut x w j=true := by
  induction n generalizing i with
  | zero => simp [found]; omega
  | succ n ih =>
    rw [found,Bool.or_eq_true,ih]
    constructor
    · rintro (hit|⟨j,lo,hi,hit⟩)
      · exact ⟨i+1,by omega,by omega,hit⟩
      · exact ⟨j,by omega,by omega,hit⟩
    · rintro ⟨j,lo,hi,hit⟩
      by_cases eq : j=i+1
      · exact Or.inl (eq ▸ hit)
      · exact Or.inr ⟨j,by omega,by omega,hit⟩

end Ssc.D1.SplitSearch


