-- Prove2me | Definitions.hex_2f.hex_d0.Def_SscPortDirectory
-- name    : SscPortDirectory
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:06:57.2939+00:00
-- url     : https://prove2.me/theorems/2fd022b7-25d8-597a-adab-498670d7335f
-- title:
--   Recovering edge endpoints from ordered ports
-- statement:
--   A verified polynomial word program recovers the unique vertex containing an edge on each side of an indexed network.

import Definitions.hex_26.hex_2a.Def_SscWordBounded
import Definitions.hex_19.hex_9a.Def_SscIncidences

namespace Ssc.D1.PortDirectory

open WordCode WordCode.WordFunction WordCode.WordRecords

def portList {e} (ps : List (Fin e)) := framed (natWord ps.length)
  (packed (fun j : Fin ps.length=>natWord ps[j.val].val))

def row {e} (ps : List (Fin e)) (tag : List Bool) := framed (portList ps) tag

def side {v e} (ps : Fin v→List (Fin e)) (tags : Fin v→List Bool) := packed (fun i=>row (ps i) (tags i))

def envelope (e l r : ℕ) (lt rt : List Bool) :=
  framed (natWord e) (framed (natWord l) (framed (natWord r) (framed lt rt)))

def degree (raw : List Bool) := (start (start raw)).length
def portAt (raw : List Bool) (j : ℕ) := (PackingPair.index j (rest (start raw))).length

theorem rowFields {e} (ps : List (Fin e)) (tag : List Bool) :
    degree (row ps tag)=ps.length ∧ rest (row ps tag)=tag ∧
      ∀ j : Fin ps.length,portAt (row ps tag) j.val=ps[j.val].val := by
  simp only [degree,portAt,row,portList,WordRecords.split,lengthNat,true_and]
  intro j
  rw [show PackingPair.index j.val (packed (fun j : Fin ps.length=>natWord ps[j.val].val))=
    natWord ps[j.val].val from PackingScore.atIndex _ j,lengthNat]

def occurrences (raw : List Bool) (e : ℕ) :=
  (Finset.range (degree raw)).sum (fun j=>if portAt raw j=e then 1 else 0)

theorem found {n} (ps : List (Fin n)) (tag : List Bool) (e : Fin n) : 0<occurrences (row ps tag) e.val ↔ e∈ps := by
  obtain ⟨len,_,atPort⟩ := rowFields ps tag
  unfold occurrences
  rw [len]
  let f (j : ℕ) := if portAt (row ps tag) j=e.val then 1 else 0
  change 0<(Finset.range ps.length).sum f ↔ _
  constructor
  · intro pos
    by_contra absent
    have zero := Finset.sum_eq_zero (s:=Finset.range ps.length) (f:=f) (fun j hj=>by
      have valid := Finset.mem_range.mp hj
      have neq : ps[j]≠e := fun h=>absent (h ▸ List.getElem_mem (l:=ps) valid)
      have port := atPort ⟨j,valid⟩
      exact if_neg (fun eq=>neq (Fin.ext (port.symm.trans eq))))
    exact (Nat.ne_of_gt pos) zero
  · intro mem
    obtain ⟨j,bounds,eq⟩ := List.mem_iff_getElem.mp mem
    have term : f j=1 := if_pos ((atPort ⟨j,bounds⟩).trans (congrArg Fin.val eq))
    have one := Finset.single_le_sum (f:=f) (fun i _=>Nat.zero_le (f i)) (Finset.mem_range.mpr bounds)
    exact (show 0<f j from term.symm ▸ Nat.zero_lt_one).trans_le one

def chooseNum {n} {f g : Store n→ℕ} {p : Store n→Bool} (P : Truth p) (F : Number f) (G : Number g) :
    Number (fun s=>if p s then f s else g s) :=
  (whenTrue P F G).convert (fun s=>by cases eq : p s <;> simp [eq])

def degreeWord {n} {f : Store n→List Bool} (F : Routine f) : Number (fun s=>degree (f s)) :=
  size (firstWord (firstWord F))

def edgeWord {n} {f : Store n→List Bool} {i : Store n→ℕ} (F : Routine f) (I : Number i) :
    Number (fun s=>portAt (f s) (i s)) :=
  size (selectWord (tailWords (firstWord F)) I)

def countWord {n} {f : Store n→List Bool} {e : Store n→ℕ} (F : Routine f) (E : Number e) :
    Number (fun s=>occurrences (f s) (e s)) := by
  let test := eqTest (edgeWord (lift F) (size (argument 0))) (lift E)
  let terms := chooseNum test (constant 1) (constant 0)
  apply (sumWithin terms (constant 1) (degreeWord F)).convert
  intro s
  apply congrArg natWord
  dsimp only
  unfold occurrences
  apply Finset.sum_congr rfl
  intro j _
  simp only [Fin.tail_cons,Fin.cons_zero,lengthNat,decide_eq_true_eq]
  split <;> decide

def owner (table : List Bool) (v e : ℕ) :=
  (Finset.range v).sum (fun j=>if 0<occurrences (PackingPair.index j table) e then j else 0)

def ownerWord {n} {f : Store n→List Bool} {v e : Store n→ℕ} (F : Routine f) (V : Number v) (E : Number e) :
    Number (fun s=>owner (f s) (v s) (e s)) := by
  let j := size (argument (0:Fin (n+1)))
  let hits := countWord (selectWord (lift F) j) (lift E)
  let terms := chooseNum (leTest (constant 1) hits) j (constant 0)
  apply (sumWithin terms V V).convert
  intro s
  apply congrArg natWord
  dsimp only
  unfold owner
  apply Finset.sum_congr rfl
  intro i hi
  have lim := Finset.mem_range.mp hi
  simp only [Fin.tail_cons,Fin.cons_zero,lengthNat,decide_eq_true_eq]
  change min (v s) (if 1≤occurrences (PackingPair.index i (f s)) (e s) then i else 0)=_
  split <;> split <;> omega

theorem numbered {v n} (ps : Fin v→List (Fin n)) (tags : Fin v→List Bool) (e : Fin n) (own : Fin v)
    (unique : ∀j,e∈ps j ↔ j=own) : owner (side ps tags) v e.val=own.val := by
  let w := side ps tags
  have ok (i : ℕ) (valid : i<v) : 0<occurrences (PackingPair.index i w) e.val ↔ i=own.val := by
    let j : Fin v := ⟨i,valid⟩
    have addr : PackingPair.index i w=row (ps j) (tags j) := PackingScore.atIndex _ j
    rw [addr,found,unique]
    exact Fin.ext_iff
  let term (i : ℕ) := if 0<occurrences (PackingPair.index i w) e.val then i else 0
  have one : term own.val=own.val := if_pos ((ok _ own.isLt).mpr rfl)
  change (Finset.range v).sum term=_
  exact (Finset.sum_eq_single_of_mem (f:=term) own.val (Finset.mem_range.mpr own.isLt) (fun j hj ne=>if_neg (fun h=>ne ((ok _ (Finset.mem_range.mp hj)).mp h)))).trans one

end Ssc.D1.PortDirectory


