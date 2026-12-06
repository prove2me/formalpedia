-- Prove2me | Definitions.hex_d8.hex_e2.Def_SscWordArgmin
-- name    : SscWordArgmin
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:05:46.127234+00:00
-- url     : https://prove2.me/theorems/d8e2f5fd-d52d-5617-88f9-2164319291ff
-- title:
--   Minimum-score selection on a finite range
-- statement:
--   A polynomial word procedure selects the least label attaining the minimum of a bounded, computed score.

import Definitions.hex_32.hex_6f.Def_SscPackingMachine
import Definitions.hex_0b.hex_23.Def_SscWordLimit
import Definitions.hex_32.hex_40.Def_SscIndexedFold

namespace Ssc.WordCode.WordArgmin

open WordProcedure Resources D1.PackingMachine UnaryArithmetic

set_option maxRecDepth 4096

def minimum (cost : ℕ→ℕ) (fallback : ℕ) : List ℕ→ℕ
  | [] => fallback
  | j::js => let r := minimum cost fallback js; if cost j≤cost r then j else r

theorem append (cost : ℕ→ℕ) (fallback : ℕ) (xs ys : List ℕ) :
    minimum cost fallback (xs++ys)=minimum cost (minimum cost fallback ys) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.cons_append,minimum,ih]

theorem rangeStep (cost : ℕ→ℕ) (fallback n : ℕ) : minimum cost fallback (List.range (n+1))=
    minimum cost (if cost n≤cost fallback then n else fallback) (List.range n) := by
  rw [List.range_succ,append]; rfl

private def ternary {w} (p : Operation w 3) : Operation w 3 where
  input := p.input
  output := p.output
  body := p.body
  eval s := p.eval ![s 0,s 1,s 2]
  polynomial := p.polynomial
  correct s := (p.correct s).trans (congrArg p.eval (by funext j; fin_cases j <;> rfl))

def clipped {w} (p : Operation w 3) (x y cap idx : List Bool) := (p.eval ![idx,x,y]).take cap.length
def value {w} (p : Operation w 3) (x y cap : List Bool) (i : ℕ) := (clipped p x y cap (List.replicate i true)).length

def test {w} (room : 9≤w) (p : Operation w 3) (i : Fin 8) : WordProcedure.Command 8 w :=
  WordProcedure.sequence [call (ternary p) 6 ![i,0,1],call (WordLimit.takePrefix.place (Fin.castLEEmb room)) 6 ![6,2]]

def step {w} (room : 9≤w) (p : Operation w 3) : WordProcedure.Command 8 w := WordProcedure.sequence [
  test room p 3,call (atMost.place (Fin.castLEEmb (by omega))) 7 ![6,4],
  call (chooseWord.place (Fin.castLEEmb (by omega))) 5 ![7,5,3],
  call (chooseWord.place (Fin.castLEEmb (by omega))) 4 ![7,4,6],clearAt 7]

theorem advanced {w} (room : 9≤w) (p : Operation w 3) (s : Store 8) :
    let z := clipped p (s 0) (s 1) (s 2) (s 3)
    (step room p).eval s= ![s 0,s 1,s 2,s 3,if z.length≤(s 4).length then z else s 4,
      if z.length≤(s 4).length then s 3 else s 5,z,[]] := by
  funext j; fin_cases j <;> simp (disch := decide) [step,test,ternary,Operation.place,WordLimit.takePrefix,
    operation,atMost,chooseWord,Function.update_of_ne,clipped]

def loop {w} (room : 9≤w) (p : Operation w 3) := counted 3 (step room p) (fun s=>congrFun (advanced room p s) 3) 0 (by
  intro B s big fit j
  rw [Nat.add_zero,advanced]
  let z := clipped p (s 0) (s 1) (s 2) (s 3)
  have small : z.length≤B := (le_trans (by simp [z,clipped] : z.length≤(s 2).length) (fit 2))
  fin_cases j
  · exact fit 0
  · exact fit 1
  · exact fit 2
  · exact fit 3
  · change (if _ then z else s 4).length≤B; split <;> first | exact small | exact fit 4
  · change (if _ then s 3 else s 5).length≤B; split <;> first | exact fit 3 | exact fit 5
  · exact small
  · exact Nat.zero_le _)

private theorem walk {w} (room : 9≤w) (p : Operation w 3) (n best : ℕ) (s : Store 8)
    (label : s 5=List.replicate best true) (score : s 4=clipped p (s 0) (s 1) (s 2) (List.replicate best true)) :
    iterate 3 (step room p).eval (List.replicate n true) s 5=
      List.replicate (minimum (value p (s 0) (s 1) (s 2)) best (List.range n)) true := by
  induction n generalizing best s with
  | zero => exact label
  | succ n ih =>
    let a := Function.update s (3:Fin 8) (List.replicate n true)
    let t := (step room p).eval a
    let cost := value p (s 0) (s 1) (s 2)
    let next := if cost n≤cost best then n else best
    have h := advanced room p a
    have x : t 0=s 0 := congrFun h 0
    have y : t 1=s 1 := congrFun h 1
    have c : t 2=s 2 := congrFun h 2
    let z := clipped p (s 0) (s 1) (s 2) (List.replicate n true)
    have lower : z.length≤(s 4).length ↔ cost n≤cost best := by rw [score]; rfl
    have won : t 5=List.replicate next true := by
      have eq : t 5=(if z.length≤(s 4).length then List.replicate n true else s 5) := congrFun h 5
      rw [eq,if_congr lower rfl rfl,label]; by_cases b : cost n≤cost best <;> simp [next,b]
    have bestCost : t 4=clipped p (t 0) (t 1) (t 2) (List.replicate next true) := by
      have eq : t 4=(if z.length≤(s 4).length then z else s 4) := congrFun h 4
      rw [eq,if_congr lower rfl rfl,x,y,c,score]; by_cases b : cost n≤cost best <;> simp [next,b,z]
    have end_ := ih next t won bestCost
    rw [x,y,c] at end_
    rw [List.replicate_succ,rangeStep]
    exact end_

def start {w} (room : 9≤w) (p : Operation w 3) : WordProcedure.Command 8 w := WordProcedure.sequence [
  clearAt 5,test room p 5,copyTo 4 6,bitAt 7 true,call ((binary BinaryWord.broadcast).place (Fin.castLEEmb (by omega))) 3 ![7,3]]

private theorem ones (n : ℕ) : BinaryWord.copies [true] n=List.replicate n true := by
  induction n with
  | zero => rfl
  | succ n ih => simp [BinaryWord.copies_succ,ih,List.replicate_succ]

def select {w} (room : 9≤w) (p : Operation w 3) : Operation (8+w) 4 :=
  operation ((start room p).thenDo (loop room p)) (Fin.castAddEmb 4) 5
    (fun a=>List.replicate (minimum (value p (a 0) (a 1) (a 2)) 0 (List.range (a 3).length)) true) (by
      intro s
      let t := (start room p).eval s
      let base := clipped p (s 0) (s 1) (s 2) []
      have h : t= ![s 0,s 1,s 2,List.replicate (s 3).length true,base,[],base,[true]] := by
        funext j; fin_cases j <;> simp (disch := decide) [t,start,test,ternary,base,clipped,Operation.place,
          WordLimit.takePrefix,operation,binary,BinaryWord.broadcast,ones,Function.update_of_ne]
      have ct : t 3=List.replicate (s 3).length true := congrFun h 3
      change iterate 3 (step room p).eval (t 3) t 5=_
      rw [ct,walk room p _ 0 t (congrFun h 5) (by simp only [h]; rfl),h]
      rfl)

theorem withLabels {k} (cost : Fin k→ℕ) (f : ℕ→ℕ) (same : ∀i : Fin k,f i.val=cost i) (start : Fin k) (xs : List (Fin k)) :
    (D1.bestLabel cost start xs).val=minimum f start.val (xs.map Fin.val) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [D1.bestLabel,List.map_cons,minimum,←ih,same]
    split <;> rfl

end Ssc.WordCode.WordArgmin


