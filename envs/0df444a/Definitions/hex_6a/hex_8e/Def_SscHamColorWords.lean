-- Prove2me | Definitions.hex_6a.hex_8e.Def_SscHamColorWords
-- name    : SscHamColorWords
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:36:45.627282+00:00
-- url     : https://prove2.me/theorems/6a8ee411-b26e-518a-9959-ec027bcba12a
-- title:
--   Coloring the boundary terminals
-- statement:
--   Fixed-width binary strings represent all equivalence relations needed by the connectivity test.

import Definitions.hex_ec.hex_cc.Def_SscCoverGuess
import Definitions.hex_4d.hex_96.Def_SscHamMasks

namespace Ssc.HamColorWords

open D1 WordCode WordFunction Segments SetMask CoverQueryTask

def width (t : ℕ) := t*CoverGuess.precision (t-1)
def label (t : ℕ) (w : List Bool) (i : Fin t) : Fin t :=
  ⟨CoverGuess.value (t-1) w i.val,(Nat.min_le_left ..).trans_lt (by have := i.isLt;omega)⟩
def listing (t : ℕ) (c : Fin t→Fin t) :=
  let p := CoverGuess.precision (t-1)
  concat t (fun i=>PascalTape.digit p (if h : i<t then (c ⟨i,h⟩).val else 0))

theorem length (t : ℕ) (c : Fin t→Fin t) : (listing t c).length=width t := by
  simp [listing,Segments.length,offset,PascalTape.digitWidth,width]

theorem covers (t : ℕ) (c : Fin t→Fin t) (j : Fin t) : label t (listing t c) j=c j := by
  let p := CoverGuess.precision (t-1)
  let part (i : ℕ) := PascalTape.digit p (if h : i<t then (c ⟨i,h⟩).val else 0)
  have len (i : ℕ) : (part i).length=p := PascalTape.digitWidth .. 
  have seg := Segments.select part j.isLt
  simp only [len,offset,Finset.sum_const,Finset.card_range,smul_eq_mul] at seg
  have small : (c j).val<2^p := (c j).isLt.trans_le (by
    have eq : t-1+1=t := by have := j.isLt;omega
    simpa only [p,CoverGuess.precision,eq] using Nat.le_pow_clog (by decide : 1<2) (t-1+1))
  apply Fin.ext
  change min (t-1) (bitsValue (BlockDigits.slice (concat t part) (j.val*p) p))=_
  rw [seg]
  simp only [part,dif_pos j.isLt,UnrankWord.value _ _ small]
  exact Nat.min_eq_right (by have := (c j).isLt;omega)

theorem ranges (t : ℕ) (c : Fin t→Fin t) : ∃j<2^width t,label t (AssignmentTask.cursor (width t) j)=c := by
  let w := listing t c
  have len : w.length=width t := length .. 
  have price : bitsValue w<2^width t := by rw [←len];exact WordCounter.below w
  refine ⟨_,price,?_⟩
  have eq : AssignmentTask.cursor (width t) (bitsValue w)=w := by
    rw [AssignmentTask.cursor,Nat.mod_eq_of_lt price]
    exact ChunkChoice.equalWord _ _ ((ChunkChoice.width ..).trans len.symm) (ChunkChoice.decode _ _ price)
  rw [eq];exact funext (covers t c)

variable {b : ℕ} {n i : Store b→ℕ} {w : Store b→List Bool}
def widthCode (N : Number n) : Number (fun x=>width (n x)) :=
  times N (CoverGuess.precisionCode (ChildMembership.minus N (constant 1)))
def labelCode (N : Number n) (W : Routine w) (I : Number i) :
    Number (fun x=>CoverGuess.value (n x-1) (w x) (i x)) := CoverGuess.valueCode (ChildMembership.minus N (constant 1)) W I

end Ssc.HamColorWords


