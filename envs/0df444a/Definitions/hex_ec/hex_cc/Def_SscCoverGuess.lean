-- Prove2me | Definitions.hex_ec.hex_cc.Def_SscCoverGuess
-- name    : SscCoverGuess
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:33:38.499092+00:00
-- url     : https://prove2.me/theorems/ecccb947-a812-5bc7-a494-d88c1c00562c
-- title:
--   Encoding of the guessed local counts
-- statement:
--   A fixed-width binary tuple ranges over all row and block quotas.

import Definitions.hex_fb.hex_cc.Def_SscCoverBuild
import Definitions.hex_84.hex_b9.Def_SscMaskFold

namespace Ssc.CoverGuess

open D1 WordCode WordFunction SetMask Segments CoverQueryTask CoverTests TapeTask

def precision (n : ℕ) := Nat.clog 2 (n+1)
def slots (z : ℕ) := z+z*z
def width (n z : ℕ) := slots z*precision n
def value (n : ℕ) (w : List Bool) (j : ℕ) :=
  min n (bitsValue (BlockDigits.slice w (j*precision n) (precision n)))
def index (z p q : ℕ) := z+p*z+q
def table (n z : ℕ) (w : List Bool) := rawWords (arrayWords z (fun p=>natWord (value n w p)))
  (arrayWords z (fun p=>arrayWords z (fun q=>natWord (value n w (index z p q))))) []

variable {b : ℕ} {n z p q j : Store b→ℕ} {w : Store b→List Bool}

def precisionCode (N : Number n) : Number (fun x=>precision (n x)) :=
  (size (one (checked ModulusParameters.degreeOp) N)).convert (fun x=>by
    change natWord (List.replicate (Nat.clog 2 ((natWord (n x)).length+1)) false).length=_
    simp [precision])

def widthCode (N : Number n) (Z : Number z) : Number (fun x=>width (n x) (z x)) :=
  times (plus Z (times Z Z)) (precisionCode N)

def natural {v : Store b→List Bool} (V : Routine v) (N : Number n) : Number (fun x=>min (n x) (bitsValue (v x))) :=
  (two (checked ModulusParameters.naturalOp) V N).convert (fun x=>by
    change natWord (min (natWord (n x)).length (bitsValue (v x)))=_
    rw [lengthNat])

def valueCode (N : Number n) (W : Routine w) (J : Number j) : Number (fun x=>value (n x) (w x) (j x)) :=
  natural (BlockDigits.sliceCode W (times J (precisionCode N)) (precisionCode N)) N

noncomputable def tableCode (N : Number n) (Z : Number z) (W : Routine w) : Routine (fun x=>table (n x) (z x) (w x)) := by
  let p := headIndex b
  let q := headIndex (b+1)
  let zz := lift (lift Z)
  let j := plus (plus zz (times (lift p) zz)) q
  let row := writeArray (valueCode (lift (lift N)) (lift (lift W)) j) (lift Z)
  apply (triple (writeArray (valueCode (lift N) (lift W) p) Z) (writeArray row Z) (literal [])).convert
  intro x; simp only [table,index,Fin.tail_cons,Fin.cons_zero,lengthNat]

theorem readArray (n i : ℕ) (f : ℕ→List Bool) (hi : i<n) : entry (arrayWords n f) i=f i := by
  rw [arrayEq f (fun j : Fin n=>f j.val) (fun _=>rfl)]
  exact PackingScore.atIndex _ ⟨i,hi⟩

theorem decodeRow {n m z : ℕ} (S : Fin m→Finset (Fin n)) (w : List Bool) (j : Fin z) :
    CoverFields.cap (CoverBuild.key S z (table n z w)) j.val=value n w j.val := by
  unfold CoverFields.cap CoverFields.guesses CoverBuild.key table
  rw [atTwo,atZero,readArray _ _ _ j.isLt,lengthNat]

theorem decodeQuota {n m z : ℕ} (S : Fin m→Finset (Fin n)) (w : List Bool) (p q : Fin z) :
    CoverFields.quota (CoverBuild.key S z (table n z w)) p.val q.val=value n w (index z p.val q.val) := by
  unfold CoverFields.quota CoverFields.guesses CoverBuild.key table
  rw [atTwo,atOne,readArray _ _ _ p.isLt,readArray _ _ _ q.isLt,lengthNat]

theorem allValues (n z : ℕ) (f : ℕ→ℕ) (ok : ∀j<slots z,f j≤n) :
    ∃t<2^width n z,∀j<slots z,value n (AssignmentTask.cursor (width n z) t) j=f j := by
  let p := precision n
  let ws (j : ℕ) := PascalTape.digit p (f j)
  let w := concat (slots z) ws
  have each (i : ℕ) : (ws i).length=p := PascalTape.digitWidth .. 
  have size : w.length=width n z := by
    change (concat (slots z) ws).length=_
    rw [Segments.length]; simp [each,offset,width,p]
  let t := bitsValue w
  have small : t<2^width n z := by rw [←size]; exact WordCounter.below w
  have same : AssignmentTask.cursor (width n z) t=w := by
    rw [AssignmentTask.cursor,Nat.mod_eq_of_lt small]
    exact ChunkChoice.equalWord _ _ ((ChunkChoice.width ..).trans size.symm) (ChunkChoice.decode _ _ small)
  refine ⟨t,small,?_⟩
  intro j hj
  have piece := Segments.select ws hj
  simp only [each,offset,Finset.sum_const,Finset.card_range,smul_eq_mul] at piece
  have room : f j<2^p := (by have := ok j hj; omega : f j<n+1).trans_le (Nat.le_pow_clog (by decide : 1<2) (n+1))
  rw [same,value]
  change min n (bitsValue (BlockDigits.slice w (j*p) p))=f j
  rw [piece,UnrankWord.value _ _ room,Nat.min_eq_right (ok j hj)]

theorem tuple {n z : ℕ} (pos : 0<z) (a : Fin z→ℕ) (r : Fin z→Fin z→ℕ)
    (smallA : ∀p,a p≤n) (smallR : ∀p q,r p q≤n) :
    ∃t<2^width n z,let w := AssignmentTask.cursor (width n z) t
      (∀p : Fin z,value n w p.val=a p) ∧ ∀p q : Fin z,value n w (index z p.val q.val)=r p q := by
  let f (j : ℕ) := if hj : j<z then a ⟨j,hj⟩ else
    if hp : (j-z)/z<z then r ⟨(j-z)/z,hp⟩ ⟨(j-z)%z,Nat.mod_lt _ pos⟩ else 0
  obtain ⟨t,ht,all_⟩ := allValues n z f (fun j _=>by dsimp only [f]; split <;> (try split) <;> first | apply smallA | apply smallR | omega)
  refine ⟨t,ht,?_,?_⟩
  · intro p
    rw [all_ _ (by unfold slots; omega)]; simp [f,p.isLt]
  · intro p q
    let i := index z p.val q.val
    have b : p.val*z+q.val<z*z := by
      calc
        _ < p.val*z+z := Nat.add_lt_add_left q.isLt _
        _ = (p.val+1)*z := (Nat.succ_mul ..).symm
        _ ≤ _ := Nat.mul_le_mul_right _ p.isLt
    have hi : i<slots z := by dsimp [i,index,slots];omega
    have a1 : i-z=p.val*z+q.val := by dsimp [i,index];omega
    have h1 : (i-z)/z=p.val := by rw [a1,Nat.mul_comm p.val z,Nat.mul_add_div pos,Nat.div_eq_of_lt q.isLt];omega
    have h2 : (i-z)%z=q.val := by rw [a1,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt q.isLt]
    change value n _ i=_
    rw [all_ i hi]
    have no : ¬i<z := by dsimp [i,index];omega
    simp [f,no,h1,h2,p.isLt]

end Ssc.CoverGuess


