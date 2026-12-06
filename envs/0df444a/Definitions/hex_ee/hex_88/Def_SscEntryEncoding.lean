-- Prove2me | Definitions.hex_ee.hex_88.Def_SscEntryEncoding
-- name    : SscEntryEncoding
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:02:18.241596+00:00
-- url     : https://prove2.me/theorems/ee88d2fe-e1a3-53c5-8ebe-570a00a4cea0
-- title:
--   Changing precision in little-endian encodings
-- statement:
--   Resizing a residue word gives the canonical word for its least nonnegative integer at the new precision. Padding creates the zero higher coordinates of a scalar in the extension.

import Definitions.hex_f6.hex_4a.Def_SscFieldRepack
import Definitions.hex_cb.hex_4c.Def_SscPacketCodec
import Definitions.hex_cf.hex_8f.Def_SscPointwise
import Mathlib.Data.Nat.Bitwise

namespace Ssc.D1.EntryEncoding

open WordCode

private theorem paddedAt (w : ℕ) (xs : List Bool) (i : ℕ) (h : i<w) :
    ((WordChunk.padded w xs)[i]?).getD false=(xs[i]?).getD false := by
  induction w generalizing xs i with
  | zero => omega
  | succ w ih =>
    cases i with
    | zero => cases xs <;> rfl
    | succ i =>
      cases xs with
      | nil => exact ih [] i (by omega)
      | cons b bs => exact ih bs i (by omega)

theorem bitAt (p : ℕ) (z : ZMod (2^p)) (i : ℕ) :
    (((TapeCodec.residue p).write z)[i]?).getD false=z.val.testBit i := by
  by_cases h : i<p
  · have hi : i<((TapeCodec.residue p).write z).length := by simpa [TapeCodec.residue] using h
    rw [List.getElem?_eq_getElem hi]; simp [TapeCodec.residue]
  · have hi : ((TapeCodec.residue p).write z).length ≤ i := by simp [TapeCodec.residue]; omega
    rw [List.getElem?_eq_none hi]
    exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (ZMod.val_lt z) (Nat.pow_le_pow_right (by decide) (by omega)))).symm

theorem resize (p q : ℕ) (z : ZMod (2^p)) :
    WordChunk.padded q ((TapeCodec.residue p).write z)=(TapeCodec.residue q).write (z.val:ZMod (2^q)) := by
  apply List.ext_getElem
  · simp [TapeCodec.residue]
  intro i left right
  have small : i<q := by simpa using left
  have a := paddedAt q ((TapeCodec.residue p).write z) i small
  rw [bitAt p z i,List.getElem?_eq_getElem left] at a
  have b := bitAt q (z.val:ZMod (2^q)) i
  rw [List.getElem?_eq_getElem right] at b
  have cast : ((z.val:ZMod (2^q))).val=z.val%(2^q) := ZMod.val_natCast _ _
  rw [cast,Nat.testBit_mod_two_pow] at b
  simp only [small,decide_true,Bool.true_and] at b
  exact a.trans b.symm

theorem padZero (xs : List Bool) (k : ℕ) : WordChunk.padded (xs.length+k) xs=xs++List.replicate k false := by
  induction xs with
  | nil =>
    simp only [List.length_nil,Nat.zero_add,List.nil_append]
    induction k with
    | zero => rfl
    | succ k ih => simp [WordChunk.padded,List.replicate_succ,ih]
  | cons x xs ih =>
    rw [List.length_cons,Nat.succ_add]
    simp [WordChunk.padded,ih]

def row (d : ℕ) {p : ℕ} (z : ZMod (2^p)) : Vector (ZMod (2^p)) (d+1) :=
  Vector.ofFn (fun i=>if i=0 then z else 0)

def block (d k p : ℕ) (z : Fin (k+1)→ZMod (2^p)) : SampleBlock d k p := Vector.ofFn (fun j=>row d (z j))

theorem rowBits (d p : ℕ) (z : ZMod (2^p)) :
    ((TapeCodec.residue p).vector (d+1)).write (row d z)=(TapeCodec.residue p).write z++List.replicate (d*p) false := by
  let enc := (TapeCodec.residue p).write
  have pieces := Pointwise.wordList enc (row d z)
  change Pointwise.words enc (row d z)=_
  rw [pieces,List.finRange_succ,List.flatMap_cons,List.flatMap_map]
  have get (i : Fin (d+1)) : (row d z).get i=(if i=0 then z else 0) := by change (Vector.ofFn _)[i.val]=_; simp
  simp only [get,if_pos rfl,Function.comp_apply,Fin.succ_ne_zero,if_false]
  have zero : enc 0=List.replicate p false := by simp [enc,TapeCodec.residue]
  have many (n : ℕ) : (List.finRange n).flatMap (fun _=>enc 0)=List.replicate (n*p) false := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.finRange_succ,List.flatMap_cons,List.flatMap_map]
      change enc 0++(List.finRange n).flatMap (fun _=>enc 0)=List.replicate ((n+1)*p) false
      rw [ih,zero,Nat.succ_mul,Nat.add_comm (n*p) p,List.replicate_add]
  simpa only [if_true,enc] using congrArg (enc z++·) (many d)

theorem rowRecode (d p q : ℕ) (z : ZMod (2^p)) :
    Repack.recode q ((d+1)*q) ((TapeCodec.residue p).write z)=
      ((TapeCodec.residue q).vector (d+1)).write (row d (z.val:ZMod (2^q))) := by
  rw [rowBits,Repack.recode,resize]
  let x := (TapeCodec.residue q).write (z.val:ZMod (2^q))
  have size : x.length=q := by simp [x,TapeCodec.residue]
  change WordChunk.padded ((d+1)*q) x=x++List.replicate (d*q) false
  rw [show (d+1)*q=x.length+d*q by rw [size,Nat.succ_mul]; omega,padZero]

theorem blockBits (d k p : ℕ) (zs : Fin (k+1)→ZMod (2^p)) :
    (TapeCodec.block d k p).write (block d k p zs)=(List.finRange (k+1)).flatMap
      (fun i=>((TapeCodec.residue p).vector (d+1)).write (row d (zs i))) := by
  let enc := ((TapeCodec.residue p).vector (d+1)).write
  change Pointwise.words enc (block d k p zs)=_
  rw [Pointwise.wordList]
  congr 1
  funext i
  change enc ((Vector.ofFn (fun j=>row d (zs j)))[i.val])=_
  simp [enc]

end Ssc.D1.EntryEncoding


