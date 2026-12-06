-- Prove2me | Definitions.hex_10.hex_d1.Def_SscCoverCountTape
-- name    : SscCoverCountTape
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:22:52.567833+00:00
-- url     : https://prove2.me/theorems/10d1e89e-6b19-5b12-bfd6-567b69579941
-- title:
--   One inclusion–exclusion summand
-- statement:
--   Compute a signed binomial summand modulo two to the power of the number of sets plus one.

import Definitions.hex_6f.hex_3e.Def_SscCoverMasks
import Definitions.hex_ad.hex_87.Def_SscSubsetTape
import Definitions.hex_aa.hex_21.Def_SscPascalTape

namespace Ssc.CoverCountTape

open D1 WordCode WordFunction SetMask CoverMasks

abbrev Residue (p : ℕ) := ZMod (2^p)
def encode (p : ℕ) (x : Residue p) := (TapeCodec.residue p).write x
def term {n m : ℕ} (sets : Fin m→Finset (Fin n)) (J : Finset (Fin m)) (r : ℕ) (D : Finset (Fin n)) : ℤ :=
  (-1:ℤ)^D.card * ((J.filter (fun j=>Disjoint D (sets j))).card.choose r : ℤ)
def total {n m : ℕ} (sets : Fin m→Finset (Fin n)) (W : Finset (Fin n)) (J : Finset (Fin m)) (r h : ℕ) : Residue (m+1) :=
  (Finset.range h).sum (fun j=>(term sets J r (SubsetTape.picked W (LeafSumMachine.assignment W.card j)):Residue (m+1)))

noncomputable def advance (n m r : ℕ) (data D J current : List Bool) :=
  let amount := PascalTape.digit (m+1) ((choices n m data D J).choose r)
  if tally n (atBit D)%2=0 then BinaryMagnitude.applyWord .add (m+1) current amount
  else BinaryMagnitude.applyWord .sub (m+1) current amount

noncomputable def routine {b : ℕ} {n m r : Store b→ℕ} {data d j old : Store b→List Bool}
    (alu : BinaryMagnitude.Sound) (N : Number n) (M : Number m) (R : Number r)
    (Data : Routine data) (D : Routine d) (J : Routine j) (Old : Routine old) :
    Routine (fun s=>advance (n s) (m s) (r s) (data s) (d s) (j s) (old s)) := by
  let P := plus M (constant 1)
  let v := PascalTape.choose alu P (possibleWord N M Data D J) R
  apply (whenTrue (eqTest (remainder (ones D N) (constant 2)) (constant 0))
    (BinaryMagnitude.calculate .add P Old v) (BinaryMagnitude.calculate .sub P Old v)).convert
  intro s; simp only [advance,decide_eq_true_eq]

theorem add (alu : BinaryMagnitude.Sound) (p : ℕ) (x y : Residue p) :
    BinaryMagnitude.applyWord .add p (encode p x) (encode p y)=encode p (x+y) := by
  rw [BinaryMagnitude.computed alu]
  unfold encode
  rw [BinaryMagnitude.valueEncoding,BinaryMagnitude.valueEncoding]
  change (TapeCodec.residue p).write ((x.val:Residue p)+(y.val:Residue p))=_
  rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]

theorem subtract (alu : BinaryMagnitude.Sound) (p : ℕ) (x y : Residue p) :
    BinaryMagnitude.applyWord .sub p (encode p x) (encode p y)=encode p (x-y) := by
  rw [BinaryMagnitude.computed alu]
  unfold encode
  rw [BinaryMagnitude.valueEncoding,BinaryMagnitude.valueEncoding]
  change (TapeCodec.residue p).write ((x.val:Residue p)-(y.val:Residue p))=_
  rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]

theorem updated {n m : ℕ} (alu : BinaryMagnitude.Sound) (sets : Fin m→Finset (Fin n)) (D : Finset (Fin n))
    (J : Finset (Fin m)) (r : ℕ) (x : Residue (m+1)) :
    advance n m r (matrix sets) (write D) (write J) (encode (m+1) x)=encode (m+1) (x+(term sets J r D:Residue (m+1))) := by
  have countD := tallyCard (atBit (write D)) D (fun i=>by simp [written])
  unfold advance
  rw [possible,countD]
  unfold PascalTape.digit
  change (if D.card%2=0 then BinaryMagnitude.applyWord .add _ (encode _ x) (encode _ _) else BinaryMagnitude.applyWord .sub _ (encode _ x) (encode _ _))=_
  rw [add alu,subtract alu]
  simp only [term,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast,neg_one_pow_eq_ite,Nat.even_iff]
  split <;> simp_all [sub_eq_add_neg]

theorem initial {n m : ℕ} (sets : Fin m→Finset (Fin n)) (W : Finset (Fin n)) (J : Finset (Fin m)) (r : ℕ) :
    PascalTape.zero (m+1)=encode _ (total sets W J r 0) := by
  simp only [total,Finset.range_zero,Finset.sum_empty,PascalTape.zeroEq]
  simp [PascalTape.digit,encode]

theorem advanceTotal {n m : ℕ} (alu : BinaryMagnitude.Sound) (sets : Fin m→Finset (Fin n)) (W : Finset (Fin n))
    (J : Finset (Fin m)) (r h : ℕ) :
    advance n m r (matrix sets) (SubsetTape.scatter n (write W) (ChunkChoice.digits W.card h))
      (write J) (encode _ (total sets W J r h))=encode _ (total sets W J r (h+1)) := by
  rw [←LeafSumMachine.assignmentWord,SubsetTape.encoded,updated alu]
  simp [total,Finset.sum_range_succ]

end Ssc.CoverCountTape


