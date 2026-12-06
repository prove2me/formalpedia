-- Prove2me | Definitions.hex_ae.hex_a6.Def_SscGreedyWords
-- name    : SscGreedyWords
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:07:39.741066+00:00
-- url     : https://prove2.me/theorems/aea64373-ec61-5354-b25a-8b1a5b0a35f2
-- title:
--   Word lengths in a greedy sweep
-- statement:
--   Controls the growth of the encoded partial coloring and the list of labels emitted while vertices are assigned.

import Definitions.hex_d1.hex_ed.Def_SscPackingChoice

namespace Ssc.D1.GreedyWords

open WordCode WordCode.WordProcedure WordCode.Resources WordRecords PackingMachine PackingPair PackingEdit PackingTable PackingChoice

def choose {l r e k} (hk : 0<k) (ends : Fin e→Fin l×Fin r) (m : Marks l r k) (v : Fin l⊕Fin r) :=
  bestLabel (scoreAt ends m v) ⟨0,hk⟩ (List.finRange k)

def sweep {l r e k} (hk : 0<k) (ends : Fin e→Fin l×Fin r) : List (Fin l⊕Fin r)→Marks l r k→Marks l r k×List (Fin k)
  | [],m => (m,[])
  | v::vs,m =>
    let c := choose hk ends m v
    let more := sweep hk ends vs (changed m c v)
    (more.1,c::more.2)

def label {k} (c : Fin k) := framed (List.replicate c.val true) []
theorem labelSize {k} (c : Fin k) : (label c).length≤2*k+1 := by
  rw [label,framedLength,List.length_replicate,List.length_nil]; have := c.isLt; omega

theorem markSize {k} (c : Option (Fin k)) : (mark c).length≤k := by
  cases c with
  | none => simp [mark]
  | some c => simpa [mark] using c.isLt

private theorem streamGrowth {α} (xs : List α) (f g : α→List Bool) (b : ℕ)
    (bound : ∀i,(g i).length≤(f i).length+b) :
    (stream (xs.map g) []).length≤(stream (xs.map f) []).length+2*b*xs.length := by
  induction xs with
  | nil => simp [stream]
  | cons i xs ih =>
    change (framed (g i) (stream (xs.map g) [])).length≤(framed (f i) (stream (xs.map f) [])).length+2*b*(xs.length+1)
    rw [framedLength,framedLength,Nat.mul_succ]; have := bound i; omega

theorem graphGrowth {l r e k} (ends : Fin e→Fin l×Fin r) (m t : Marks l r k) :
    (graph ends t).length≤(graph ends m).length+8*e*k := by
  have each (i : Fin e) : (edge ends t.1 t.2 i).length≤(edge ends m.1 m.2 i).length+4*k := by
    simp only [edge,quadLength,List.length_replicate]
    have x := markSize (t.1 (ends i).1); have y := markSize (t.2 (ends i).2); omega
  have h := streamGrowth (List.finRange e) _ _ _ each
  simp only [List.length_finRange,←List.ofFn_eq_map] at h
  simp only [graph,PackingScore.programData,PackingScore.env,framedLength,List.length_replicate]
  have eq : 2*(4*k)*e=8*e*k := by ring
  rw [eq] at h; omega

def capacity (x n side : List Bool) :=
  let input := true::true::(x++n++side)
  let square := BinaryWord.copies input input.length
  let a := square++square
  let b := a++a
  let c := b++b
  c++c

theorem capacitySize (x n side : List Bool) :
    (capacity x n side).length=16*(x.length+n.length+side.length+2)^2 := by
  simp only [capacity,List.length_append,List.length_cons,UnaryArithmetic.sizeCopies]; ring

theorem initialRoom {l r e k} (ends : Fin e→Fin l×Fin r) (m : Marks l r k) (clock flag : List Bool) :
    let x := graph ends m
    (∀ t : Marks l r k,(graph ends t).length≤(capacity x clock flag).length) ∧ clock.length*(2*k+1)≤(capacity x clock flag).length := by
  let x := graph ends m
  let B := x.length+clock.length+flag.length+2
  have p := PackingScore.parameters (k:=k) (edge ends m.1 m.2)
  have K : k≤x.length := by
    have sz : (PackingScore.colors x).length=k := (congrArg List.length p.1).trans List.length_replicate
    exact sz ▸ indexBound 0 x
  have E : e≤x.length := by
    have sz : (PackingScore.count x).length=e := (congrArg List.length p.2.1).trans List.length_replicate
    exact sz ▸ (indexBound 0 (rest x)).trans (shrinks x)
  have b : 1≤B := by dsimp [B]; omega
  have xb : x.length≤B := by dsimp [B]; omega
  have cb : clock.length≤B := by dsimp [B]; omega
  have square : e*k≤B*B := Nat.mul_le_mul (E.trans xb) (K.trans xb)
  have Bsq : B≤B*B := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right B b
  change (∀t, (graph ends t).length≤(capacity x clock flag).length) ∧ _
  rw [capacitySize]
  change (∀t, (graph ends t).length≤16*B^2) ∧ clock.length*(2*k+1)≤16*B^2
  rw [pow_two]; constructor
  · intro t; have h := graphGrowth ends m t
    change (graph ends t).length≤x.length+8*e*k at h
    rw [Nat.mul_assoc] at h; omega
  · have bound := Nat.mul_le_mul cb (by omega : 2*k+1≤3*B)
    have eq : B*(3*B)=3*(B*B) := by ring
    rw [eq] at bound; omega

end Ssc.D1.GreedyWords


