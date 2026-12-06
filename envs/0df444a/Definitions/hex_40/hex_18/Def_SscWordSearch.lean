-- Prove2me | Definitions.hex_40.hex_18.Def_SscWordSearch
-- name    : SscWordSearch
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:01:59.933576+00:00
-- url     : https://prove2.me/theorems/40183b79-aa8f-51ca-beb2-4a9649e1ae9b
-- title:
--   First successful binary search candidate
-- statement:
--   Scan binary words in a supplied finite range, retaining the first word accepted by a polynomial-time predicate.

import Definitions.hex_6b.hex_e7.Def_SscWordProcedureOps
import Definitions.hex_3d.hex_eb.Def_SscWordCounter

namespace Ssc.WordCode.WordSearch

open WordProcedure Resources

structure Test (w : ℕ) where
  op : Operation w 2
  truth : List Bool→List Bool→Bool
  correct (s : Store 2) : op.eval s=[truth (s 0) (s 1)]

def increment : Operation 4 1 where
  input := Fin.castAddEmb 3
  output := 0
  body := WordCounter.program
  eval s := (WordCounter.scan true (s 0)).1
  polynomial := WordCounter.polynomial
  correct s := (WordCounter.run s).1

def rev {w} := (binary BinaryWord.rev).place ((Fin.castAddEmb 4).trans (Fin.natAddEmb w))
def zeros {w} := (binary BinaryWord.zeros).place ((Fin.castAddEmb 4).trans (Fin.natAddEmb w))
def inc {w} := increment.place ((Fin.castAddEmb 5).trans (Fin.natAddEmb w))
def testOp {w} (p : Test w) := p.op.place (Fin.castAddEmb 9)

def chooseWord (b : Bool) (word old : List Bool) :=
  if old.headD false then old else if b then true::word else old

def remember {w} : WordProcedure.Command 6 (w+9) :=
  branchOn 4 (branchOn 5 idle (sequence [copyTo 4 3,pushAt 4 true])) idle

private theorem rememberEval {w} (s : Store 6) :
    (remember (w:=w)).eval s=Function.update s 4 (chooseWord ((s 5).headD false) (s 3) (s 4)) := by
  simp only [remember,branch_eval,seq_cons,seq_nil,then_eval,copyTo_eval,pushAt_eval,idle_eval,chooseWord,Function.update_self]
  cases a : (s 4).headD false <;> cases b : (s 5).headD false <;>
    simp only [Bool.false_eq_true,if_false,if_true] <;> funext j <;> by_cases e : j=4 <;> simp [e,Function.update_of_ne]

def testWord {w} (p : Test w) : WordProcedure.Command 6 (w+9) := sequence [call rev 3 ![0,0],call (testOp p) 5 ![3,2]]

private theorem testEval {w} (p : Test w) (s : Store 6) :
    (testWord p).eval s=Function.update (Function.update s 3 (s 0).reverse) 5 [p.truth (s 0).reverse (s 2)] := by
  simp only [testWord,seq_cons,seq_nil,call_eval,testOp,Operation.place,rev,binary,BinaryWord.rev,p.correct]
  rfl

def step {w} (p : Test w) : WordProcedure.Command 6 (w+9) := sequence [testWord p,remember,call inc 0 ![0]]

private def pre (s : Store 6) (b : Bool) :=
  Function.update (Function.update (Function.update s 3 (s 0).reverse) 5 [b]) 4 (chooseWord b (s 0).reverse (s 4))

theorem stepEval {w} (p : Test w) (s : Store 6) :
    (step p).eval s=Function.update (pre s (p.truth (s 0).reverse (s 2))) 0 (WordCounter.scan true (s 0)).1 := by
  simp only [step,seq_cons,seq_nil,rememberEval,testEval,call_eval,inc,Operation.place,increment,pre]
  rfl

private theorem keep {w} (p : Test w) (s : Store 6) : (step p).eval s 1=s 1 := by
  rw [stepEval]; simp (disch := decide) [pre,Function.update_of_ne]

private theorem growth {w} (p : Test w) (n : ℕ) (s : Store 6) (big : 2≤n) (fits : Fits s n) : Fits ((step p).eval s) (n+1) := by
  rw [stepEval]
  apply fits_update
  · unfold pre
    apply fits_update
    · apply fits_update
      · exact fits_update (fits_mono fits (by omega)) _ _ (by simp; have := fits 0; omega)
      · simp
    · unfold chooseWord; split
      · have := fits 4; omega
      · split
        · simp only [List.length_cons,List.length_reverse]; have := fits 0; omega
        · have := fits 4; omega
  · rw [WordCounter.width]; have := fits 0; omega

def search {w} (p : Test w) : WordProcedure.Command 6 (w+9) := sequence [
  call zeros 0 ![0,0],clearAt 4,counted 1 (step p) (keep p) 1 (growth p)]

/-- The counter is little-endian. Its reversal visits coefficient words in the
lexicographic order used by the modulus search. A leading one marks a successful search. -/
def scan (test : List Bool→List Bool→Bool) (env : List Bool) : ℕ→List Bool→List Bool→List Bool
  | 0,_,old => old
  | n+1,x,old => scan test env n (WordCounter.scan true x).1 (chooseWord (test x.reverse env) x.reverse old)

private theorem walk {w} (p : Test w) (xs : List Bool) (s : Store 6) :
    iterate 1 (step p).eval xs s 4=scan p.truth (s 2) xs.length (s 0) (s 4) := by
  induction xs generalizing s with
  | nil => rfl
  | cons b xs ih =>
    let a := Function.update s (1:Fin 6) xs
    let t := (step p).eval a
    change iterate 1 (step p).eval xs t 4=_
    rw [ih]
    simp (disch := decide) [t,stepEval,pre,a,Function.update_of_ne,scan]

def findWord {w} (p : Test w) : Operation (6+(w+9)) 3 :=
  operation (search p) (Fin.castAddEmb 3) 4
    (fun s=>scan p.truth (s 2) (s 1).length (List.replicate (s 0).length false) []) (by
      intro s
      let a := (sequence (w:=w+9) [call zeros (0:Fin 6) ![0,0],clearAt 4]).eval s
      change iterate 1 (step p).eval (a 1) a 4=_
      rw [walk]
      simp (disch := decide) [a,zeros,binary,BinaryWord.zeros,Operation.place,Function.comp_def,Function.update_of_ne] <;> rfl)

end Ssc.WordCode.WordSearch


