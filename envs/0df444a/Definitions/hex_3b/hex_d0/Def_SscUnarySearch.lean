-- Prove2me | Definitions.hex_3b.hex_d0.Def_SscUnarySearch
-- name    : SscUnarySearch
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:02:22.765424+00:00
-- url     : https://prove2.me/theorems/3bd01381-fb45-5676-a179-f1a74f41d96a
-- title:
--   Scanning a numerical predicate
-- statement:
--   A finite program scans a unary range in ascending order and returns the largest accepted index, with zero as the fallback.

import Definitions.hex_10.hex_15.Def_SscWordProcedureInit

namespace Ssc.WordCode.UnarySearch

open WordProcedure Resources

/-- Largest accepted positive index scanned so far, with zero as the initial fallback. -/
def scan (f : ℕ→Bool) : ℕ→ℕ→ℕ→ℕ
  | 0,_,best => best
  | n+1,i,best => scan f n (i+1) (if f (i+1) then i+1 else best)

theorem threshold (f : ℕ→Bool) (bound : ℕ) (test : ∀i,f i=true ↔ i≤bound) (n start : ℕ) :
    scan f n start (min start bound)=min (start+n) bound := by
  induction n generalizing start with
  | zero => simp [scan]
  | succ n ih =>
    rw [scan]
    have update : (if f (start+1) then start+1 else min start bound)=min (start+1) bound := by
      split
      · exact (min_eq_left ((test _).mp ‹_›)).symm
      · have h : ¬start+1≤bound := fun t=>‹¬f (start+1)=true› ((test _).mpr t)
        omega
    rw [update,ih]; congr 1; omega

def condition {w} (p : Operation w 3) (x y : List Bool) (i : ℕ) :=
  (p.eval ![List.replicate i true,x,y]).headD false

private def ternary {w} (p : Operation w 3) : Operation w 3 where
  input := p.input
  output := p.output
  body := p.body
  eval s := p.eval ![s 0,s 1,s 2]
  polynomial := p.polynomial
  correct s := (p.correct s).trans (congrArg p.eval (by funext i; fin_cases i <;> rfl))

def step {w} (p : Operation w 3) : WordProcedure.Command 6 w := WordProcedure.sequence [
  pushAt 3 true,call (ternary p) 5 ![3,0,1],branchOn 5 idle (copyTo 4 3),clearAt 5]

theorem advanced {w} (p : Operation w 3) (s : Store 6) :
    (step p).eval s= ![s 0,s 1,s 2,true::s 3,
      if (p.eval ![true::s 3,s 0,s 1]).headD false then true::s 3 else s 4,[]] := by
  cases h : (p.eval ![true::s 3,s 0,s 1]).headD false <;>
    simp only [List.headD_eq_head?_getD] at h <;> funext j <;> fin_cases j <;> simp (disch := decide) [step,ternary,Function.update_of_ne,List.headD_eq_head?_getD,h]

def loop {w} (p : Operation w 3) : WordProcedure.Command 6 w := counted 2 (step p) (fun s=>congrFun (advanced p s) 2) 1 (by
  intro B s H fits j
  rw [advanced]; fin_cases j
  · exact (fits 0).trans (by omega)
  · exact (fits 1).trans (by omega)
  · exact (fits 2).trans (by omega)
  · exact Nat.succ_le_succ (fits 3)
  · change (if _ then true::s 3 else s 4).length≤_
    split
    · exact Nat.succ_le_succ (fits 3)
    · exact (fits 4).trans (by omega)
  · exact Nat.zero_le _)

private theorem traversed {w} (p : Operation w 3) (count : List Bool) (i best : ℕ) (s : Store 6)
    (number : s 3=List.replicate i true) (winner : s 4=List.replicate best true) :
    iterate 2 (step p).eval count s 4=List.replicate (scan (condition p (s 0) (s 1)) count.length i best) true := by
  induction count generalizing i best s with
  | nil => exact winner
  | cons b bs ih =>
    let a := Function.update s (2:Fin 6) bs
    let t := (step p).eval a
    let f := condition p (s 0) (s 1)
    have x : t 0=s 0 := congrFun (advanced p a) 0
    have y : t 1=s 1 := congrFun (advanced p a) 1
    have next : t 3=List.replicate (i+1) true := by
      rw [List.replicate_succ,←number]; exact congrFun (advanced p a) 3
    have best' : t 4=List.replicate (if f (i+1) then i+1 else best) true := by
      have eq := congrFun (advanced p a) 4
      change t 4=(if (p.eval ![true::s 3,s 0,s 1]).headD false then true::s 3 else s 4) at eq
      rw [number,←List.replicate_succ,winner] at eq
      change t 4=(if f (i+1) then List.replicate (i+1) true else List.replicate best true) at eq
      cases h : f (i+1) <;> simpa [h] using eq
    have more := ih (i+1) (if f (i+1) then i+1 else best) t next best'
    rw [x,y] at more
    exact more

def prepare {w} (p : Operation w 3) : WordProcedure.Command 6 w := WordProcedure.sequence [clearAt 3,clearAt 4,loop p]

def lastIndex {w} (p : Operation w 3) : Operation (6+w) 3 :=
  operation (prepare p) (Fin.castAddEmb 3) 4
    (fun a=>List.replicate (scan (condition p (a 0) (a 1)) (a 2).length 0 0) true) (by
      intro s
      let t := Function.update (Function.update s (3:Fin 6) []) 4 []
      exact traversed p (t 2) 0 0 t rfl rfl)

end Ssc.WordCode.UnarySearch


