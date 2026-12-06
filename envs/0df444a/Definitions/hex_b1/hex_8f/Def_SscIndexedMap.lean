-- Prove2me | Definitions.hex_b1.hex_8f.Def_SscIndexedMap
-- name    : SscIndexedMap
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:02:38.109159+00:00
-- url     : https://prove2.me/theorems/b18f8b75-9009-57b1-9120-3a4df38fa8af
-- title:
--   Ordered generation of a bounded word table
-- statement:
--   A polynomial finite-stack program evaluates a word function at every index and retains the terms in ascending order.

import Definitions.hex_32.hex_40.Def_SscIndexedFold

namespace Ssc.WordCode.IndexedMap

open WordProcedure Resources IndexedFold

set_option maxRecDepth 4096

def reverseOp {w} (space : 5≤w) := (binary BinaryWord.rev).place (Fin.castLEEmb space)
def reversedCode {w} (space : 5≤w) (p : Operation w 3) : WordProcedure.Command 4 w :=
  WordProcedure.sequence [call p 3 ![0,1,2],call (reverseOp space) 3 ![3,3]]

private theorem args (s : Store 4) : s ∘ (![0,1,2] : Fin 3→Fin 4)= ![s 0,s 1,s 2] := by
  funext j; fin_cases j <;> rfl

def reversed {w} (space : 5≤w) (p : Operation w 3) : Operation (4+w) 3 := operation (reversedCode space p) (Fin.castAddEmb 1) 3
  (fun s=>(p.eval ![s 0,s 1,s 2]).reverse) (by
    intro s
    change (reversedCode space p).eval s 3=(p.eval ![s 0,s 1,s 2]).reverse
    simp only [reversedCode,seq_cons,seq_nil,call_eval,reverseOp,Operation.place,binary,BinaryWord.rev,Function.update_self]
    rw [args]; rfl)

def code {w} (room : 9≤w) (p : Operation w 3) : WordProcedure.Command 5 (6+(4+w)) := WordProcedure.sequence [
  call (collect (by omega) (reversed (by omega) p)) 4 ![0,1,2,3],call (reverseOp (by omega)) 4 ![4,4]]

def program {w} (room : 9≤w) (p : Operation w 3) : Operation (5+(6+(4+w))) 4 :=
  operation (code room p) (Fin.castAddEmb 1) 4
    (fun a=>(emitted (reversed (by omega) p) (a 0) (a 1) (a 2).length (a 3).length).reverse) (by
      intro s
      change (code room p).eval s 4=(emitted (reversed (by omega) p) (s 0) (s 1) (s 2).length (s 3).length).reverse
      simp (disch := decide) [code,reverseOp,Operation.place,binary,BinaryWord.rev,collect,operation])

theorem ascending {w} (room : 9≤w) (p : Operation w 3) (x y cap count : List Bool)
    (fits : ∀i<count.length,(p.eval ![List.replicate i true,x,y]).length≤cap.length) :
    (program room p).eval ![x,y,cap,count]=(List.range count.length).flatMap (fun i=>p.eval ![List.replicate i true,x,y]) := by
  let f (i : ℕ) := p.eval ![List.replicate i true,x,y]
  suffices eq : ∀n,(∀i<n,(f i).length≤cap.length) →
      (emitted (reversed (by omega) p) x y cap.length n).reverse=(List.range n).flatMap f from eq _ fits
  intro n h
  induction n with
  | zero => rfl
  | succ n ih =>
    have a : chunk (reversed (by omega : 5≤w) p) x y cap.length n=(f n).reverse := by
      change ((f n).reverse.take cap.length)=(f n).reverse
      apply List.take_of_length_le
      simpa only [List.length_reverse] using h n (by omega)
    rw [emitted,a,List.reverse_append,ih (fun i hi=>h i (by omega)),List.reverse_reverse,List.range_succ,List.flatMap_append]
    simp

end Ssc.WordCode.IndexedMap


