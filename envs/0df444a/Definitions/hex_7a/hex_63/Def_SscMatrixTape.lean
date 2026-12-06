-- Prove2me | Definitions.hex_7a.hex_63.Def_SscMatrixTape
-- name    : SscMatrixTape
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:08:20.807505+00:00
-- url     : https://prove2.me/theorems/7a638bba-fc4b-50af-a2d0-a8fd17b176fe
-- title:
--   External incidence and adjacency matrices
-- statement:
--   Parse the original dimension headers and produce the correct row of the input matrix at each index.

import Definitions.hex_87.hex_09.Def_SscSetMask
import Definitions.hex_d8.hex_70.Def_SscExternalFields

namespace Ssc.MatrixTape

open D1 WordCode WordFunction SetMask

def cells {m n : ℕ} (f : Fin m→Fin n→Bool) :=
  (List.finRange m).flatMap (fun i=>(List.finRange n).flatMap (fun u=>symbolBits (bit (f i u))))

theorem headerCover {n m : ℕ} (k : ℕ) (f : Fin m→Finset (Fin n)) :
    (encodeCover k f).flatMap symbolBits=UnaryReader.encoded n (UnaryReader.encoded m
      (UnaryReader.encoded k (cells (fun i u=>decide (u∈f i))))) := by
  simp [encodeCover,UnaryReader.encoded,cells,List.flatMap_map,List.flatMap_assoc,List.append_assoc,Function.comp_def]

theorem headerArcs {n : ℕ} (E : Arcs n) :
    (encodeDigraph E).flatMap symbolBits=UnaryReader.encoded n (cells (fun i u=>decide ((i,u)∈E))) := by
  simp [encodeDigraph,UnaryReader.encoded,cells,List.flatMap_map,List.flatMap_assoc,List.append_assoc,Function.comp_def]

theorem fieldAt {α : Type} (items : List α) (record : α→List Bool) (w : ℕ)
    (sz : ∀a,(record a).length=w) (i u : ℕ) (hi : i < items.length) (hu : u<w) :
    atBit (items.flatMap record) (i*w+u)=atBit (record items[i]) u := by
  induction items generalizing i with
  | nil => simp at hi
  | cons a more ih =>
    cases i with
    | zero =>
      have h : u<(record a).length := (sz a).symm ▸ hu
      simp only [Nat.zero_mul,Nat.zero_add,List.flatMap_cons,List.getElem_cons_zero]
      rw [atList _ _ (by simp; omega),List.getElem_append_left h,atList _ _ h]
    | succ i =>
      rw [List.flatMap_cons,show (i+1)*w+u=(record a).length+(i*w+u) by rw [sz,Nat.succ_mul]; omega]
      change BinaryMagnitude.top (((record a) ++ more.flatMap record).drop ((record a).length+(i*w+u))) = _
      rw [List.drop_length_add_append]
      exact ih i (by simpa using hi)

theorem bitSize (b : Bool) : (symbolBits (bit b)).length=2 := by cases b <;> rfl
theorem bitHead (b : Bool) : atBit (symbolBits (bit b)) 0=b := by cases b <;> rfl

theorem location {m n : ℕ} (f : Fin m→Fin n→Bool) (i : Fin m) (u : Fin n) :
    atBit (cells f) (2*(i.val*n+u.val))=f i u := by
  let row := fun j : Fin m=>(List.finRange n).flatMap (fun x=>symbolBits (bit (f j x)))
  have sz (j : Fin m) : (row j).length=n*2 := by
    simp [row,List.length_flatMap,bitSize]
  change atBit ((List.finRange m).flatMap row) _=_
  rw [show 2*(i.val*n+u.val)=i.val*(n*2)+(u.val*2) by ring,
    fieldAt _ row (n*2) sz i.val (u.val*2) (by simp) (by omega)]
  simp only [List.getElem_finRange]
  change atBit ((List.finRange n).flatMap (fun x=>symbolBits (bit (f i x)))) (u.val*2)=_
  rw [show u.val*2=u.val*2+0 by omega,
    fieldAt _ _ 2 (fun j=>bitSize _) u.val 0 (by simp) (by decide)]
  simp [bitHead]

def field (raw : List Bool) := (ExternalFields.number raw).length
def tail (raw : List Bool) := ExternalFields.rest raw

variable {b : ℕ} {x : Store b→List Bool} {m n : Store b→ℕ}

def first (X : Routine x) : Number (fun s=>field (x s)) := size (one (checked ExternalFields.valueOp) X)
def rest (X : Routine x) : Routine (fun s=>tail (x s)) := one (checked ExternalFields.restOp) X

@[simp] theorem readField (n : ℕ) (extra : List Bool) : field (UnaryReader.encoded n extra)=n := by
  simp [field,(ExternalFields.split n extra).1]
@[simp] theorem readTail (n : ℕ) (extra : List Bool) : tail (UnaryReader.encoded n extra)=extra := (ExternalFields.split ..).2

def packMatrix (m n : ℕ) (data : List Bool) := arrayWords m (fun i=>make n (fun u=>atBit data (2*(i*n+u))))

noncomputable def packRoutine (M : Number m) (N : Number n) (X : Routine x) :
    Routine (fun s=>packMatrix (m s) (n s) (x s)) := by
  let addr := times (constant 2) (plus (times (lift (headIndex b)) (lift (lift N))) (headIndex (b+1)))
  let cell := get (lift (lift X)) addr
  apply (writeArray (tab cell (lift N)) M).convert
  intro s
  simp only [packMatrix,Fin.tail_cons,Fin.cons_zero,lengthNat]

theorem packCorrect {n m : ℕ} (sets : Fin m→Finset (Fin n)) :
    packMatrix m n (cells (fun i u=>decide (u∈sets i)))=packed (fun i=>write (sets i)) := by
  apply arrayEq
  intro i
  apply same
  exact fun u=>location _ i u

end Ssc.MatrixTape


