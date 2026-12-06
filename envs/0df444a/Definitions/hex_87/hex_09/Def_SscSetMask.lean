-- Prove2me | Definitions.hex_87.hex_09.Def_SscSetMask
-- name    : SscSetMask
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:07:53.597487+00:00
-- url     : https://prove2.me/theorems/870919e2-ec2a-5aad-9253-210118427a51
-- title:
--   Bit masks indexed by a finite universe
-- statement:
--   Finite set membership, cardinality and tabulation agree with the word routines on little-endian masks.

import Definitions.hex_68.hex_e7.Def_SscBinaryCompare
import Definitions.hex_a2.hex_16.Def_SscWordSelection

namespace Ssc.SetMask

open D1 WordCode WordFunction WordSelection

def atBit (xs : List Bool) (i : ℕ) := BinaryMagnitude.top (xs.drop i)
def make (n : ℕ) (f : ℕ→Bool) := (List.range n).map f
def write {n : ℕ} (S : Finset (Fin n)) := List.ofFn (fun i=>decide (i∈S))
def read (n : ℕ) (xs : List Bool) := members n (atBit xs)
def tally (n : ℕ) (f : ℕ→Bool) := (indices n f).length

theorem atList (xs : List Bool) (i : ℕ) (h : i<xs.length) : atBit xs i=xs[i] := by
  rw [atBit,List.drop_eq_getElem_cons h]; rfl

theorem created (n : ℕ) (f : ℕ→Bool) (i : Fin n) : atBit (make n f) i.val=f i.val := by
  rw [atList _ _ (by simpa [make] using i.isLt)]; simp [make]

theorem written {n : ℕ} (S : Finset (Fin n)) (i : Fin n) : atBit (write S) i.val=decide (i∈S) := by
  rw [atList _ _ (by simpa [write] using i.isLt)]; simp [write]

theorem decoded {n : ℕ} (S : Finset (Fin n)) : read n (write S)=S := by
  ext i; simp [read,members,written]

theorem tallyCard {n : ℕ} (f : ℕ→Bool) (S : Finset (Fin n)) (h : ∀i : Fin n,f i.val=true ↔ i∈S) : tally n f=S.card := by
  rw [tally,cardinal]; apply congrArg Finset.card; ext i; simp [members,h]

theorem same {n : ℕ} (f : ℕ→Bool) (S : Finset (Fin n)) (h : ∀i : Fin n,f i.val=decide (i∈S)) :
    make n f=write S := by
  unfold make write
  rw [show List.range n=(List.finRange n).map Fin.val by simp,List.map_map,List.ofFn_eq_map]
  exact List.map_congr_left (fun i _=>h i)

variable {b : ℕ} {x : Store b→List Bool} {i d : Store b→ℕ} {f g : Store b→Bool}

def get (X : Routine x) (I : Number i) : Truth (fun s=>atBit (x s) (i s)) :=
  BinaryMagnitude.front (BinaryMagnitude.skip X I)

def neg (F : Truth f) : Truth (fun s=> !(f s)) :=
  (whenTrue F (literal [false]) (literal [true])).convert (fun s=>by cases h : f s <;> simp [h])

def conj (F : Truth f) (G : Truth g) : Truth (fun s=>f s && g s) :=
  (whenTrue F G (literal [false])).convert (fun s=>by cases h : f s <;> simp [h])

def disj (F : Truth f) (G : Truth g) : Truth (fun s=>f s || g s) :=
  (whenTrue F (literal [true]) G).convert (fun s=>by cases h : f s <;> simp [h])

theorem singletonMap {α β : Type} (f : α→β) (xs : List α) : xs.flatMap (fun x=>[f x])=xs.map f := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [ih]

noncomputable def tab {f : Store (b+1)→Bool} (F : Truth f) (D : Number d) :
    Routine (fun s=>make (d s) (fun i=>f (Fin.cons (natWord i) s))) :=
  (tabulate F D).convert (fun s=>singletonMap _ _)

noncomputable def number {f : Store (b+1)→Bool} (F : Truth f) (D : Number d) :
    Number (fun s=>tally (d s) (fun i=>f (Fin.cons (natWord i) s))) := count F D

def headIndex (b : ℕ) := size (argument (0:Fin (b+1)))

noncomputable def ones (X : Routine x) (D : Number d) :
    Number (fun s=>tally (d s) (atBit (x s))) :=
  (number (get (lift X) (headIndex b)) D).convert (fun s=>by simp only [Fin.tail_cons,Fin.cons_zero,lengthNat])

noncomputable def any {f : Store (b+1)→Bool} (F : Truth f) (D : Number d) :
    Truth (fun s=>decide (0<tally (d s) (fun i=>f (Fin.cons (natWord i) s)))) :=
  leTest (constant 1) (number F D)

noncomputable def none {f : Store (b+1)→Bool} (F : Truth f) (D : Number d) :
    Truth (fun s=>decide (tally (d s) (fun i=>f (Fin.cons (natWord i) s))=0)) :=
  eqTest (number F D) (constant 0)

theorem tallyZero {n : ℕ} (f : ℕ→Bool) : tally n f=0 ↔ ∀i : Fin n,f i.val=false := by
  rw [tally,cardinal,Finset.card_eq_zero]
  simp [Finset.eq_empty_iff_forall_notMem,members]

theorem tallyPos {n : ℕ} (f : ℕ→Bool) : 0<tally n f ↔ ∃i : Fin n,f i.val=true := by
  rw [tally,cardinal,Finset.card_pos]; simp [Finset.Nonempty,members]

end Ssc.SetMask


