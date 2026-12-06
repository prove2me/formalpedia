-- Prove2me | Definitions.hex_26.hex_2a.Def_SscWordBounded
-- name    : SscWordBounded
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:06:33.655424+00:00
-- url     : https://prove2.me/theorems/262a5931-ac24-57a7-bd18-00164a4dba18
-- title:
--   Polynomial loops for tabulation and summation
-- statement:
--   Compiles a finite comprehension into an actual word routine, with explicit bounds on each emitted word or summand.

import Definitions.hex_18.hex_3a.Def_SscWordNumbers
import Definitions.hex_1c.hex_11.Def_SscPackingScore

namespace Ssc.WordCode.WordFunction

open WordProcedure WordRecords

def lift {n} {f : Store n→List Bool} (F : Routine f) : Routine (fun s : Store (n+1)=>f (Fin.tail s)) :=
  compose F (fun i=>argument i.succ)

def packList {n : ℕ} (ls : List (Fin n)) : Routine (fun s=>stream (ls.map s) []) :=
  match ls with
  | [] => literal []
  | i::is => framedWord (argument i) (packList is)

def packed {n : ℕ} (s : Store n) := stream (List.ofFn s) []

def packStore (n : ℕ) : Routine (@packed n) := (packList (List.finRange n)).convert (fun s=>by
  simp [packed,List.ofFn_eq_map])

private def getArg (n : ℕ) (j : Fin n) : Routine (fun s : Store 3=>D1.PackingPair.index j.val (s 1)) :=
  selectWord (argument 1) (constant j.val)

private def inner {n} (f : Store (n+1)→List Bool) (s : Store 3) :=
  f (Fin.cons (s 0) (fun j=>D1.PackingPair.index j.val (s 1)))

private def step {n} {f : Store (n+1)→List Bool} (F : Routine f) : Routine (inner f) := by
  let G : Fin (n+1)→Store 3→List Bool := Fin.cons (fun s=>s 0) (fun j s=>D1.PackingPair.index j.val (s 1))
  let Q : ∀i,Routine (G i) := Fin.cases (argument 0) (fun i=>getArg n i)
  apply (compose F Q).convert
  intro s; apply congrArg f
  funext i; refine Fin.cases ?_ (fun j=>?_) i <;> rfl

private def clipped {n} {f : Store (n+1)→List Bool} (F : Routine f) :
    Routine (fun s : Store 3=>(inner f s).take (s 2).length) :=
  two (checked WordLimit.takePrefix) (step F) (argument 2)

def mapWithin {n} {f : Store (n+1)→List Bool} {c d : Store n→ℕ} (F : Routine f) (C : Number c) (D : Number d) :
    Routine (fun s=>(List.range (d s)).flatMap (fun i=>(f (Fin.cons (natWord i) s)).take (c s))) := by
  let h := clipped F
  let p := h.op.place (Fin.natAddEmb 9)
  let pro := IndexedMap.program (Nat.le_add_right 9 h.width) p
  apply (four (checked pro) (packStore n) C C D).convert
  intro s
  have run (i : ℕ) : p.eval ![natWord i,packed s,natWord (c s)]=(f (Fin.cons (natWord i) s)).take (c s) := by
    rw [show p.eval=h.op.eval from rfl,h.runs]
    change (f (Fin.cons (natWord i) (fun j=>D1.PackingPair.index j.val (packed s)))).take (natWord (c s)).length=_
    have dec : (fun j : Fin n=>D1.PackingPair.index j.val (packed s))=s := funext (D1.PackingScore.atIndex s)
    rw [dec,lengthNat]
  have fit (i) (_ : i < (natWord (d s)).length) :
      (p.eval ![List.replicate i true,packed s,natWord (c s)]).length≤(natWord (c s)).length := by
    rw [show List.replicate i true=natWord i from rfl,run,List.length_take,lengthNat]
    exact min_le_left .. 
  rw [show pro=IndexedMap.program (Nat.le_add_right 9 h.width) p from rfl,IndexedMap.ascending _ _ _ _ _ _ fit,lengthNat]
  apply congrArg ((List.range (d s)).flatMap)
  exact funext run

theorem concatLength (f : ℕ→List Bool) (n : ℕ) :
    ((List.range n).flatMap f).length=(Finset.range n).sum (fun i=>(f i).length) := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,List.flatMap_append,Finset.sum_range_succ,ih]

def sumWithin {n} {f : Store (n+1)→ℕ} {c d : Store n→ℕ} (F : Number f) (C : Number c) (D : Number d) :
    Number (fun s=>(Finset.range (d s)).sum (fun i=>min (c s) (f (Fin.cons (natWord i) s)))) :=
  (size (mapWithin F C D)).convert (fun s=>by
    apply congrArg natWord
    change ((List.range (d s)).flatMap (fun i=>(natWord (f (Fin.cons (natWord i) s))).take (c s))).length=_
    rw [concatLength]
    simp)

end Ssc.WordCode.WordFunction


