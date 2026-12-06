-- Prove2me | Definitions.hex_6f.hex_3e.Def_SscCoverMasks
-- name    : SscCoverMasks
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:08:16.412079+00:00
-- url     : https://prove2.me/theorems/6f3ee4c9-f321-54b1-a55b-be62a932c7cf
-- title:
--   Incidence operations for Set Cover
-- statement:
--   Compute the union of selected sets, eligible input sets and the number avoiding a selected group of elements.

import Definitions.hex_87.hex_09.Def_SscSetMask
import Definitions.hex_ed.hex_ef.Def_SscCoverOracle

namespace Ssc.CoverMasks

open D1 WordCode WordFunction SetMask

def row (data : List Bool) (j : ℕ) := PackingPair.index j data
def matrix {n m : ℕ} (sets : Fin m→Finset (Fin n)) := packed (fun j=>write (sets j))
def united (n m : ℕ) (data s : List Bool) :=
  make n (fun u=>decide (0<tally m (fun j=>atBit s j && atBit (row data j) u)))
def separate (n : ℕ) (a b : List Bool) := decide (tally n (fun u=>atBit a u && atBit b u)=0)
def contained (n : ℕ) (a b : List Bool) := decide (tally n (fun u=>atBit a u && !(atBit b u))=0)
def minus (n : ℕ) (a b : List Bool) := make n (fun u=>atBit a u && !(atBit b u))
def eligible (n m : ℕ) (data x : List Bool) := make m (fun j=>contained n (row data j) x)
def choices (n m : ℕ) (data d jset : List Bool) := tally m (fun j=>atBit jset j && separate n d (row data j))

variable {b : ℕ} {n m : Store b→ℕ} {x y d : Store b→List Bool}
def indexWord {j : Store b→ℕ} (D : Routine d) (J : Number j) : Routine (fun s=>row (d s) (j s)) := selectWord D J

noncomputable def unionWord (N : Number n) (M : Number m) (D : Routine d) (X : Routine x) :
    Routine (fun s=>united (n s) (m s) (d s) (x s)) := by
  let u := lift (headIndex b)
  let j := headIndex (b+1)
  let F := conj (get (lift (lift X)) j) (get (indexWord (lift (lift D)) j) u)
  apply (tab (any F (lift M)) N).convert
  intro s; simp only [united,Fin.tail_cons,Fin.cons_zero,lengthNat]

noncomputable def disjointWord (N : Number n) (X : Routine x) (Y : Routine y) :
    Truth (fun s=>separate (n s) (x s) (y s)) := by
  let u := headIndex b
  apply (none (conj (get (lift X) u) (get (lift Y) u)) N).convert
  intro s; simp only [separate,Fin.tail_cons,Fin.cons_zero,lengthNat]

noncomputable def subsetWord (N : Number n) (X : Routine x) (Y : Routine y) :
    Truth (fun s=>contained (n s) (x s) (y s)) := by
  let u := headIndex b
  apply (none (conj (get (lift X) u) (neg (get (lift Y) u))) N).convert
  intro s; simp only [contained,Fin.tail_cons,Fin.cons_zero,lengthNat]

noncomputable def minusWord (N : Number n) (X : Routine x) (Y : Routine y) :
    Routine (fun s=>minus (n s) (x s) (y s)) := by
  let u := headIndex b
  apply (tab (conj (get (lift X) u) (neg (get (lift Y) u))) N).convert
  intro s; simp only [minus,Fin.tail_cons,Fin.cons_zero,lengthNat]

noncomputable def poolWord (N : Number n) (M : Number m) (D : Routine d) (X : Routine x) :
    Routine (fun s=>eligible (n s) (m s) (d s) (x s)) := by
  let F := subsetWord (lift N) (indexWord (lift D) (headIndex b)) (lift X)
  apply (tab F M).convert
  intro s; simp only [eligible,Fin.tail_cons,Fin.cons_zero,lengthNat]

noncomputable def possibleWord (N : Number n) (M : Number m) (D : Routine d) (X : Routine x) (J : Routine y) :
    Number (fun s=>choices (n s) (m s) (d s) (x s) (y s)) := by
  let j := headIndex b
  let F := conj (get (lift J) j) (disjointWord (lift N) (lift X) (indexWord (lift D) j))
  apply (number F M).convert
  intro s; simp only [choices,Fin.tail_cons,Fin.cons_zero,lengthNat]

theorem rowEq {n m : ℕ} (sets : Fin m→Finset (Fin n)) (j : Fin m) : row (matrix sets) j.val=write (sets j) :=
  PackingScore.atIndex _ j

theorem noCommon {n : ℕ} (A B : Finset (Fin n)) : separate n (write A) (write B)=decide (Disjoint A B) := by
  apply Bool.eq_iff_iff.mpr
  simp only [separate,decide_eq_true_eq,tallyZero,written,Bool.and_eq_false_iff,decide_eq_false_iff_not,Finset.disjoint_left]
  constructor
  · intro h i ha hb; exact (h i).elim (fun bad=>bad ha) (fun bad=>bad hb)
  · intro h i; by_cases ha : i∈A
    · exact .inr (h ha)
    · exact .inl ha

theorem containedEq {n : ℕ} (A B : Finset (Fin n)) : contained n (write A) (write B)=decide (A⊆B) := by
  apply Bool.eq_iff_iff.mpr
  simp only [contained,decide_eq_true_eq,tallyZero,written,Bool.and_eq_false_iff,Bool.not_eq_false',decide_eq_false_iff_not,Finset.subset_iff]
  constructor
  · intro h i ha; exact (h i).resolve_left (fun bad=>bad ha)
  · intro h i; by_cases ha : i∈A
    · exact .inr (h ha)
    · exact .inl ha

theorem unionEq {n m : ℕ} (sets : Fin m→Finset (Fin n)) (S : Finset (Fin m)) :
    united n m (matrix sets) (write S)=write (covered sets S) := by
  apply same
  intro u
  apply Bool.eq_iff_iff.mpr
  simp [tallyPos,written,rowEq,covered]

theorem difference {n : ℕ} (A B : Finset (Fin n)) : minus n (write A) (write B)=write (A\B) := by
  apply same
  intro u
  apply Bool.eq_iff_iff.mpr
  simp [written]

theorem pool {n m : ℕ} (sets : Fin m→Finset (Fin n)) (X : Finset (Fin n)) :
    eligible n m (matrix sets) (write X)=write (CoverOracle.eligible sets X) := by
  apply same
  intro j
  simp [rowEq,containedEq,CoverOracle.eligible]

theorem possible {n m : ℕ} (sets : Fin m→Finset (Fin n)) (D : Finset (Fin n)) (J : Finset (Fin m)) :
    choices n m (matrix sets) (write D) (write J)=(J.filter (fun j=>Disjoint D (sets j))).card := by
  apply tallyCard
  intro j
  simp [written,rowEq,noCommon]

end Ssc.CoverMasks


