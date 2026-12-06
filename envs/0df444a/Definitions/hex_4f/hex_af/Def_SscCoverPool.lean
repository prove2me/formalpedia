-- Prove2me | Definitions.hex_4f.hex_af.Def_SscCoverPool
-- name    : SscCoverPool
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:32:04.917578+00:00
-- url     : https://prove2.me/theorems/4fafb8ae-6b75-5e5b-adca-799d1ed30351
-- title:
--   Lists of incidences by group
-- statement:
--   Construct ordered lists of the allowed pairs in every row and column group.

import Definitions.hex_8a.hex_1e.Def_SscCoverProjection
import Mathlib.Logic.Equiv.Fin.Basic

namespace Ssc.CoverPool

open D1 WordCode WordFunction WordSelection SetMask CoverGrid

def group {a z : ℕ} (positive : 0<z) (i : Fin a) : Fin z := ⟨i.val%z,Nat.mod_lt _ positive⟩
def flag (n z p q : ℕ) (data : List Bool) (t : ℕ) :=
  decide (t/n%z=p) && decide (t%n%z=q) && atBit (CoverMasks.row data (t/n)) (t%n)

def pool {n m : ℕ} (sets : Fin m→Finset (Fin n)) (z p q : ℕ) :=
  members (m*n) (flag n z p q (CoverMasks.matrix sets))

def edge {n m : ℕ} (sets : Fin m→Finset (Fin n)) (z p q : ℕ) (j : Fin (pool sets z p q).card) :=
  finProdFinEquiv.symm ((pool sets z p q).orderEmbOfFin rfl j)

def graph {n m z : ℕ} (sets : Fin m→Finset (Fin n)) (positive : 0<z) (r : ℕ→ℕ→ℕ) (cap : Fin z→ℕ) : CoverGrid.Data n m z :=
  ⟨fun p q=>(pool sets z p q).card,edge sets z,r,cap,group positive⟩

theorem has {n m : ℕ} (sets : Fin m→Finset (Fin n)) (z p q : ℕ) (t : Fin (m*n)) :
    t∈pool sets z p q ↔ (finProdFinEquiv.symm t).1.val%z=p ∧ (finProdFinEquiv.symm t).2.val%z=q ∧
      (finProdFinEquiv.symm t).2∈sets (finProdFinEquiv.symm t).1 := by
  let i := t.divNat
  let u := t.modNat
  change t∈Finset.univ.filter (fun j : Fin (m*n)=>flag n z p q (CoverMasks.matrix sets) j.val) ↔ _
  rw [Finset.mem_filter,and_iff_right (Finset.mem_univ _)]
  change ((decide (i.val%z=p) && decide (u.val%z=q) && atBit (CoverMasks.row (CoverMasks.matrix sets) i.val) u.val)=true) ↔ _
  rw [CoverMasks.rowEq,written]
  simp only [Bool.and_eq_true,decide_eq_true_eq,and_assoc]
  rfl

theorem correct {n m z : ℕ} (sets : Fin m→Finset (Fin n)) (pos : 0<z) (r : ℕ→ℕ→ℕ) (cap : Fin z→ℕ) :
    CoverProjection.Incidences (graph sets pos r cap) sets (group pos) := by
  let D := graph sets pos r cap
  constructor
  · intro p q j
    have ok := (has sets z p.val q.val _).1 ((pool sets z p.val q.val).orderEmbOfFin_mem rfl j)
    exact ⟨Fin.ext ok.1,Fin.ext ok.2.1,ok.2.2⟩
  · intro p q
    exact finProdFinEquiv.symm.injective.comp ((pool sets z p.val q.val).orderEmbOfFin rfl).injective
  · intro i u h
    let p := group pos i
    let q := group pos u
    let F := pool sets z p.val q.val
    let t : Fin (m*n) := finProdFinEquiv (i,u)
    have eq : finProdFinEquiv.symm t=(i,u) := finProdFinEquiv.symm_apply_apply _
    have included : t∈F := (has sets z p.val q.val t).2 (by rw [eq]; exact ⟨rfl,rfl,h⟩)
    have inRange : t∈Set.range (F.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact included
    obtain ⟨j,hj⟩ := inRange
    exact ⟨j,(congrArg finProdFinEquiv.symm hj).trans eq⟩

variable {b : ℕ} {n m z p q t : Store b→ℕ} {d : Store b→List Bool}

def test (N : Number n) (Z : Number z) (P : Number p) (Q : Number q) (D : Routine d) (T : Number t) :
    Truth (fun x=>flag (n x) (z x) (p x) (q x) (d x) (t x)) := by
  let i := quotient T N
  let u := remainder T N
  exact conj (conj (eqTest (remainder i Z) P) (eqTest (remainder u Z) Q)) (get (CoverMasks.indexWord D i) u)

noncomputable def numberOf (N : Number n) (M : Number m) (Z : Number z) (P : Number p) (Q : Number q) (D : Routine d) :
    Number (fun x=>tally (m x*n x) (flag (n x) (z x) (p x) (q x) (d x))) := by
  apply (number (test (lift N) (lift Z) (lift P) (lift Q) (lift D) (headIndex b)) (times M N)).convert
  intro x; simp only [Fin.tail_cons,Fin.cons_zero,lengthNat]

noncomputable def tableOf (N : Number n) (M : Number m) (Z : Number z) (P : Number p) (Q : Number q) (D : Routine d) :
    Routine (fun x=>table (m x*n x) (flag (n x) (z x) (p x) (q x) (d x))) := by
  apply (collect (test (lift N) (lift Z) (lift P) (lift Q) (lift D) (headIndex b)) (times M N)).convert
  intro x; simp only [Fin.tail_cons,Fin.cons_zero,lengthNat]

theorem countExact {n m : ℕ} (sets : Fin m→Finset (Fin n)) (z p q : ℕ) :
    tally (m*n) (flag n z p q (CoverMasks.matrix sets))=(pool sets z p q).card := cardinal .. 

theorem entryExact {n m : ℕ} (sets : Fin m→Finset (Fin n)) (z p q : ℕ) (j : Fin (pool sets z p q).card) :
    let tab := table (m*n) (flag n z p q (CoverMasks.matrix sets))
    let index := (PackingPair.index j.val tab).length
    index/n=(edge sets z p q j).1.val ∧ index%n=(edge sets z p q j).2.val := by
  dsimp only
  rw [WordSelection.lookup _ _ j,lengthNat]
  exact ⟨rfl,rfl⟩

end Ssc.CoverPool


