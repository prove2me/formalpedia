-- Prove2me | Definitions.hex_d1.hex_ed.Def_SscPackingChoice
-- name    : SscPackingChoice
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:07:12.756192+00:00
-- url     : https://prove2.me/theorems/d1ed60fa-b5fb-568b-83f9-f8c4fe6f7062
-- title:
--   Conditional-expectation color choice
-- statement:
--   Composes trial table updates, exact score evaluation and minimum-score selection for a chosen vertex.

import Definitions.hex_7e.hex_d0.Def_SscPackingTable
import Definitions.hex_d8.hex_e2.Def_SscWordArgmin

namespace Ssc.D1.PackingChoice

open WordCode WordCode.WordProcedure WordCode.Resources PackingMachine PackingPair PackingEdit PackingTable PackingScore

set_option maxRecDepth 4096
set_option maxHeartbeats 1300000

abbrev Marks (l r k : ℕ) := (Fin l→Option (Fin k))×(Fin r→Option (Fin k))

def graph {l r e k} (ends : Fin e→Fin l×Fin r) (m : Marks l r k) := programData (k:=k) (edge ends m.1 m.2)
def site {l r} : Fin l⊕Fin r→List Bool
  | .inl i => four [false] (List.replicate i.val true) [] []
  | .inr i => four [true] (List.replicate i.val true) [] []
def changed {l r k} (m : Marks l r k) (c : Fin k) : Fin l⊕Fin r→Marks l r k
  | .inl i => (Function.update m.1 i (some c),m.2)
  | .inr i => (m.1,Function.update m.2 i (some c))

def actionWord (location digit : List Bool) := four (PackingPair.index 0 location) (PackingPair.index 1 location) (true::digit) []

def actionCode : Command 7 15 := sequence [
  call (field 0) 2 ![0],call (field 1) 3 ![0],pushAt 1 true,clearAt 4,call (quad.place (Fin.castAddEmb 1)) 5 ![2,3,1,4]]

def makeAction : Operation 22 2 := operation actionCode (Fin.castAddEmb 5) 5 (fun s=>actionWord (s 0) (s 1)) (by
  intro s; change actionCode.eval s 5=actionWord (s 0) (s 1)
  simp (disch := decide) [actionCode,Operation.place,field,quad,operation,actionWord,Function.update_of_ne])

def testCode : Command 5 64 := sequence [
  call (makeAction.place (Fin.castAddEmb 42)) 3 ![2,0],call (PackingTable.update.place (Fin.castAddEmb 8)) 4 ![1,3],
  call PackingScore.evaluate 4 ![4]]

def trial : Operation 69 3 := operation testCode (Fin.castAddEmb 2) 4
  (fun s=>PackingScore.total (updated (s 1) (actionWord (s 2) (s 0)))) (by
    intro s; change testCode.eval s 4=PackingScore.total (updated (s 1) (actionWord (s 2) (s 0)))
    simp (disch := decide) [testCode,Operation.place,makeAction,PackingTable.update,PackingScore.evaluate,operation,Function.update_of_ne])

theorem stored {l r e k} (ends : Fin e→Fin l×Fin r) (m : Marks l r k) (vertex : Fin l⊕Fin r) (c : Fin k) :
    updated (graph ends m) (actionWord (site vertex) (List.replicate c.val true))=graph ends (changed m c vertex) := by
  cases vertex with
  | inl v =>
    have h := fields [false] (List.replicate v.val true) [] []
    have a : actionWord (site (.inl (β:=Fin r) v)) (List.replicate c.val true)=action false v.val c.val := by
      simp only [site,actionWord,h.1,h.2.1,action,List.replicate_succ]
    rw [a]; exact written _ _ _ (editLeft ends m.1 m.2 v c)
  | inr v =>
    have h := fields [true] (List.replicate v.val true) [] []
    have a : actionWord (site (.inr (α:=Fin l) v)) (List.replicate c.val true)=action true v.val c.val := by
      simp only [site,actionWord,h.1,h.2.1,action,List.replicate_succ]
    rw [a]; exact written _ _ _ (editRight ends m.1 m.2 v c)

def cap (x : List Bool) :=
  let a := true::x
  let b := BinaryWord.copies a a.length
  BinaryWord.copies b b.length

theorem capLength (x : List Bool) : (cap x).length=(x.length+1)^4 := by
  simp only [cap,UnaryArithmetic.sizeCopies,List.length_cons]; ring

def choiceCode : Command 5 77 := sequence [
  call (inputHead (by decide)) 2 ![0],copyTo 3 0,pushAt 3 true,call (mul (by decide)) 3 ![3,3],
  call (mul (by decide)) 3 ![3,3],call (WordArgmin.select (by decide) trial) 4 ![0,1,3,2]]

def choice (x loc : List Bool) := List.replicate
  (WordArgmin.minimum (WordArgmin.value trial x loc (cap x)) 0 (List.range (colors x).length)) true

def select : Operation 82 2 := operation choiceCode (Fin.castAddEmb 3) 4 (fun s=>choice (s 0) (s 1)) (by
  intro s; change choiceCode.eval s 4=choice (s 0) (s 1)
  simp (disch := decide) [choiceCode,inputHead,WordRecords.headOp,Operation.place,mul,binary,BinaryWord.broadcast,WordArgmin.select,
    operation,Function.update_of_ne,choice,cap,colors])

def scoreAt {l r e k} (ends : Fin e→Fin l×Fin r) (m : Marks l r k) (v : Fin l⊕Fin r) (c : Fin k) :=
  score ends (changed m c v).1 (changed m c v).2

theorem scoreBound {l r e k} (hk : 0<k) (ends : Fin e→Fin l×Fin r) (m : Marks l r k) :
    score ends m.1 m.2≤e*(e*(k*k)) := by
  calc
    _ ≤ Finset.univ.sum (fun _ : Fin e=>Finset.univ.sum (fun _ : Fin e=>k*k)) :=
      Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>Nat.mul_le_mul (PackingPair.bound hk m.1 _ _) (PackingPair.bound hk m.2 _ _)))
    _ = _ := by simp

theorem chosen {l r e k} (hk : 0<k) (ends : Fin e→Fin l×Fin r) (m : Marks l r k) (v : Fin l⊕Fin r) :
    choice (graph ends m) (site v)=List.replicate (bestLabel (scoreAt ends m v) ⟨0,hk⟩ (List.finRange k)).val true := by
  let x := graph ends m
  let P := parameters (k:=k) (edge ends m.1 m.2)
  have count_ : (count x).length=e := (congrArg List.length P.2.1).trans List.length_replicate
  have colors_ : (colors x).length=k := (congrArg List.length P.1).trans List.length_replicate
  let B := x.length+1
  have leK : k≤B := by
    have h := indexBound 0 x; change (colors x).length≤x.length at h; dsimp [B]; omega
  have leE : e≤B := by
    have h := (indexBound 0 (WordRecords.rest x)).trans (WordRecords.shrinks x)
    change (count x).length≤x.length at h; dsimp [B]; omega
  have room : e*(e*(k*k))≤(cap x).length := calc
    _ ≤ B*(B*(B*B)) := Nat.mul_le_mul leE (Nat.mul_le_mul leE (Nat.mul_le_mul leK leK))
    _ = _ := by rw [capLength]; dsimp [B]; ring
  have exact_ (c : Fin k) : WordArgmin.value trial x (site v) (cap x) c.val=scoreAt ends m v c := by
    change ((PackingScore.total (updated (graph ends m) (actionWord (site v) (List.replicate c.val true)))).take (cap x).length).length=_
    rw [stored,List.length_take]
    let z := changed m c v
    have val : (PackingScore.total (graph ends z)).length=score ends z.1 z.2 := PackingScore.correct hk ends z.1 z.2
    rw [val,min_eq_right ((scoreBound hk ends z).trans room)]; rfl
  have eq := WordArgmin.withLabels (scoreAt ends m v) _ exact_ ⟨0,hk⟩ (List.finRange k)
  have indices : (List.finRange k).map Fin.val=List.range k := by simp
  rw [indices] at eq
  change List.replicate (WordArgmin.minimum (WordArgmin.value trial x (site v) (cap x)) 0 (List.range (colors x).length)) true=_
  rw [colors_,←eq]

end Ssc.D1.PackingChoice


