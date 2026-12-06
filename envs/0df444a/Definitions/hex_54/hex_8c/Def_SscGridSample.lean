-- Prove2me | Definitions.hex_54.hex_8c.Def_SscGridSample
-- name    : SscGridSample
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:11:41.016774+00:00
-- url     : https://prove2.me/theorems/548cd9a6-06da-5af3-941b-23db0e0e3d3c
-- title:
--   Grid coefficients in the extension ring
-- statement:
--   Reduce odd-denominator coefficients modulo a power of two, embed the residues into the truncated extension, and evaluate them at a supplied point.

import Definitions.hex_ff.hex_1a.Def_SscTowerFunction
import Definitions.hex_ee.hex_88.Def_SscEntryEncoding
import Definitions.hex_ca.hex_9d.Def_SscGridFractions
import Definitions.hex_20.hex_cd.Def_SscRationalResidueMachine

namespace Ssc.D1.GridSample

open WordCode WordCode.WordFunction CoefficientList

abbrev blockSize (w : List Bool) (p ell : ℕ) := ell*(w.length*p)

private theorem constantBytes {A} (ops : RingCode A) (enc : A→List Bool) (size n : ℕ) (x : A)
    (zero : enc ops.zero=List.replicate size false) :
    Pointwise.words enc (RingCode.constantRow ops n x)=enc x++List.replicate (n*size) false := by
  have cols : (RingCode.constantRow ops n x).toList=x::List.replicate n ops.zero := by
    simp [RingCode.constantRow,Vector.toList_ofFn,List.ofFn_succ]
  rw [Pointwise.words,cols,List.flatMap_cons]; congr 1
  clear cols
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.flatMap_cons,zero,ih,Nat.succ_mul,Nat.add_comm]
    exact (List.replicate_add ..).symm

theorem scalar {d k p} (w : Fin (d+1)→Bool) (z : ZMod (2^p)) :
    WordChunk.padded (blockSize (List.ofFn w) p (k+1)) ((TapeCodec.residue p).write z)=
    (TapeCodec.block d k p).write (RingCode.towerScalar (RingCode.bitVector w) z) := by
  let low := RingCode.bitVector (p:=p) w
  let b := (TapeCodec.residue p).write
  let inner := (RingCode.residues p).quotient low
  let enc := Pointwise.words (n:=d+1) b
  let row := RingCode.constantRow (RingCode.residues p) d z
  have inZ : enc inner.zero=List.replicate ((d+1)*p) false := TowerWords.innerZero _ _
  have inRow : enc row=b z++List.replicate (d*p) false :=
    constantBytes (RingCode.residues p) b _ d z (by simp [b,RingCode.residues,TapeCodec.residue])
  have len : (b z).length=p := by simp [b,TapeCodec.residue]
  change WordChunk.padded _ (b z)=Pointwise.words enc (RingCode.constantRow inner k row)
  rw [constantBytes inner enc _ k row inZ,inRow,List.append_assoc,←List.replicate_add]
  have size : blockSize (List.ofFn w) p (k+1)=(b z).length+(d*p+k*((d+1)*p)) := by
    simp only [blockSize,List.length_ofFn,len]; ring
  rw [size,EntryEncoding.padZero]

def rawResidue (p : ℕ) (raw : List Bool) :=
  let q := BinaryRat.value raw
  ResidueFunction.write p ((q.num:ZMod (2^p))*ResidueFunction.newton (q.den:ZMod (2^p)) p)

def atIndex (raw : List Bool) (i : ℕ) := (field raw i)

def evalStep (w : List Bool) (p ell : ℕ) (z raw : List Bool) (i : ℕ) (acc : List Bool) :=
  let a := WordChunk.padded (blockSize w p ell) (rawResidue p (atIndex raw (width raw-1-i)))
  TowerFunction.applyWord .add w p ell a (TowerFunction.applyWord .mul w p ell z acc)

noncomputable def stepCode {n} {w z x y : Store n→List Bool} {p ell i : Store n→ℕ} (sound : BinaryMagnitude.Sound)
    (W : Routine w) (P : Number p) (E : Number ell) (Z : Routine z) (X : Routine x) (I : Number i) (Y : Routine y) :
    Routine (fun s=>evalStep (w s) (p s) (ell s) (z s) (x s) (i s) (y s)) := by
  let sizeWord := times E (times (size W) P)
  let idx := GridConstruction.difference (pred (size (firstWord X))) I
  let c := BinaryRat.parse sound (selectWord (tailWords X) idx)
  let a := BinaryMagnitude.pad (ResidueFunction.reduce sound P c) sizeWord
  exact TowerFunction.call .add W P E a (TowerFunction.call .mul W P E Z Y)

def horner (s : Store 5) :=
  let n := width (s 4)
  let cap := blockSize (s 0) (s 1).length (s 2).length
  WordFold.run (fun t : Store 7=>evalStep (t 2) (t 3).length (t 4).length (t 5) (t 6) (t 0).length (t 1)) s
    (WordChunk.padded cap []) n cap

noncomputable def evaluate (sound : BinaryMagnitude.Sound) : Routine horner := by
  let cap := times (size (argument (2:Fin 5))) (times (size (argument 0)) (size (argument 1)))
  let step := stepCode sound (argument (2:Fin 7)) (size (argument 3)) (size (argument 4)) (argument 5) (argument 6) (size (argument 0)) (argument 1)
  exact WordFold.routine step (BinaryMagnitude.pad (literal []) cap) (size (firstWord (argument 4))) cap

theorem gridOdd {a : ℕ} (c h r : Grid a) (P : Polynomial dyadicIntegers)
    (equal : RingCode.readPolynomial id (gridCoefficients c h r)=P.map dyadicIntegers.subtype) :
    ∀q∈gridCoefficients c h r,Odd (Rat.den q) := by
  have lookup (xs : List ℚ) (i : ℕ) : (RingCode.readPolynomial id xs).coeff i=CoefficientList.get 0 xs i := by
    induction xs generalizing i with
    | nil => simp [RingCode.readPolynomial,CoefficientList.get]
    | cons x xs ih => cases i <;> simp [RingCode.readPolynomial,CoefficientList.get,Polynomial.coeff_X_mul,ih]
  intro q hq
  obtain ⟨i,hi,atI⟩ := List.mem_iff_getElem.mp hq
  have eq := congrArg (fun p : Polynomial ℚ=>p.coeff i) equal
  simp only [lookup,CoefficientList.get,List.getElem?_eq_getElem hi,Option.getD_some,atI,Polynomial.coeff_map] at eq
  let x := P.coeff i
  have unit : IsUnit ((x.val.den:ℕ):ZMod (2^1)) := by
    have hh := (PadicInt.isUnit_den (p:=2) x.val (intoPadic x).property).map (PadicInt.toZModPow 1)
    simpa only [map_natCast] using hh
  have cp : x.val.den.Coprime 2 := (ZMod.isUnit_iff_coprime _ 2).mp (by simpa only [pow_one] using unit)
  have same : q=x.val := eq
  rw [same]; exact Nat.coprime_two_right.mp cp

end Ssc.D1.GridSample


