-- Prove2me | Definitions.hex_cb.hex_3c.Def_SscPackingPair
-- name    : SscPackingPair
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:05:42.407653+00:00
-- url     : https://prove2.me/theorems/cb3c4d84-9306-557b-837a-cb941e02b9ea
-- title:
--   Conditional collision weight of two edges
-- statement:
--   A finite word program extracts the two endpoint colors and computes the product of the left and right contributions.

import Definitions.hex_32.hex_6f.Def_SscPackingMachine
import Definitions.hex_74.hex_5d.Def_SscWordRecords

namespace Ssc.D1.PackingPair

open WordCode WordCode.WordProcedure WordCode.Resources WordRecords PackingMachine

def index (n : ℕ) (data : List Bool) := start (skipWords n data)

def seed {v w} (i : Fin v) : ℕ→Command v w
  | 0 => clearAt i
  | n+1 => (seed i n).thenDo (pushAt i true)

theorem seeded {v w} (i : Fin v) (n : ℕ) (s : Store v) :
    (seed (w:=w) i n).eval s=Function.update s i (List.replicate n true) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [seed,then_eval,pushAt_eval,ih,Function.update_self,List.replicate_succ]
    funext j; by_cases h : j=i <;> simp [h,Function.update_of_ne]

def fieldCode (n : ℕ) : Command 2 13 := (seed 1 n).thenDo (call WordRecords.get 1 ![0,1])
def field (n : ℕ) : Operation 15 1 := operation (fieldCode n) (Fin.castAddEmb 1) 1
  (fun s=>index n (s 0)) (by
    intro s; simp (disch := decide) [fieldCode,seeded,WordRecords.get,operation,Function.update_of_ne,index] <;> rfl)

def four (a b c d : List Bool) := framed a (framed b (framed c (framed d [])))

theorem fields (a b c d : List Bool) :
    let w := four a b c d
    index 0 w=a ∧ index 1 w=b ∧ index 2 w=c ∧ index 3 w=d := by
  simp [four,index,skipWords,WordRecords.split]

def atField (n : ℕ) := (field n).place (Fin.castAddEmb 7)
def pairCode : Command 10 22 := sequence [
  call (atField 0) 3 ![0],call (atField 0) 4 ![1],call (atField 1) 5 ![0],call (atField 1) 6 ![1],
  call agree 7 ![3,4,5,6,2],
  call (atField 2) 3 ![0],call (atField 2) 4 ![1],call (atField 3) 5 ![0],call (atField 3) 6 ![1],
  call agree 8 ![3,4,5,6,2],call ((binary BinaryWord.broadcast).place (Fin.castAddEmb 17)) 9 ![8,7]]

def side (i j : ℕ) (x y colors : List Bool) := weight (index i x) (index i y) (index j x) (index j y) colors
def pairWord (x y colors : List Bool) := BinaryWord.copies (side 2 3 x y colors) (side 0 1 x y colors).length

def pair : Operation 32 3 := operation pairCode (Fin.castAddEmb 7) 9
  (fun s=>pairWord (s 0) (s 1) (s 2)) (by
    intro s
    simp (disch := decide) [pairCode,atField,field,Operation.place,agree,operation,binary,BinaryWord.broadcast,
      Function.update_of_ne,pairWord,side] <;> rfl)

def edge {l r e k} (ends : Fin e→Fin l×Fin r) (f : Fin l→Option (Fin k)) (g : Fin r→Option (Fin k)) (i : Fin e) :=
  four (List.replicate (ends i).1.val true) (mark (f (ends i).1))
    (List.replicate (ends i).2.val true) (mark (g (ends i).2))

theorem value {l r e k} (ends : Fin e→Fin l×Fin r) (f : Fin l→Option (Fin k)) (g : Fin r→Option (Fin k)) (i j : Fin e) :
    (pairWord (edge ends f g i) (edge ends f g j) (List.replicate k true)).length=
      agreeScore f (ends i).1 (ends j).1*agreeScore g (ends i).2 (ends j).2 := by
  have x := fields (List.replicate (ends i).1.val true) (mark (f (ends i).1)) (List.replicate (ends i).2.val true) (mark (g (ends i).2))
  have y := fields (List.replicate (ends j).1.val true) (mark (f (ends j).1)) (List.replicate (ends j).2.val true) (mark (g (ends j).2))
  unfold pairWord side edge
  rw [UnaryArithmetic.sizeCopies,x.1,y.1,x.2.1,y.2.1,x.2.2.1,y.2.2.1,x.2.2.2,y.2.2.2,agrees,agrees]

theorem bound {α : Type} [DecidableEq α] {k} (hk : 0<k) (f : α→Option (Fin k)) (a b : α) : agreeScore f a b≤k := by
  unfold agreeScore
  split
  · exact le_rfl
  · cases x : f a <;> cases y : f b <;> simp [x,y] <;> first | omega | split <;> omega

end Ssc.D1.PackingPair


