-- Prove2me | Definitions.hex_ff.hex_3e.Def_SscHermiteTerm
-- name    : SscHermiteTerm
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:15:16.363232+00:00
-- url     : https://prove2.me/theorems/ff3ed6e5-f05b-59ce-bcce-e694031e5545
-- title:
--   Compute one term in exact Hermite recovery
-- statement:
--   The machine constructs the normalized weight, evaluates it at the origin, reads the quotient coefficient, and multiplies by the local-coordinate power.

import Definitions.hex_de.hex_bf.Def_SscHermiteQuotient
import Definitions.hex_65.hex_1d.Def_SscRationalHorner
import Definitions.hex_b0.hex_c7.Def_SscRecoveryTerms

namespace Ssc.D1.HermiteTerm

open WordCode WordFunction WordRecords JetTape HermiteIndices

def point (N c t : ℕ) : ℚ := ((c:ℤ)-(slot N c t:ℤ):ℤ)/(N:ℚ)

theorem realPoint {a : ℕ} (c t : Grid a) : point (2^(a+1)) c.val t.val= -(centeredGridRep c t:ℚ)/(2:ℚ)^(a+1) := by
  simp only [point,slot,centeredGridRep,ZMod.val_add,Nat.cast_pow,Nat.cast_ofNat,Int.cast_sub,Int.cast_natCast,neg_sub]

def power (z : ℚ) (i : ℕ) := JetTape.cell (JetIteration.eval false (array [z]) i) 0

theorem scalarMul (x y : ℚ) : RationalJet.mul [x] [y]=[x*y] := by
  simp [RationalJet.mul,RationalJet.add,RingCode.addCoefficients,RationalJet.scalar]

theorem powerList (z : ℚ) (i : ℕ) : RationalJet.ops.power [1] [z] i=[z^i] := by
  induction i with
  | zero => simp [RingCode.power]
  | succ i ih => change RationalJet.mul (RationalJet.ops.power [1] [z] i) [z]=_; rw [ih,scalarMul,pow_succ]

theorem powerEq (alg : JetProduct.Sound) (add : JetUnits.Sound) (z : ℚ) (i : ℕ) : power z i=z^i := by
  rw [power,JetIteration.correct alg add]; change JetTape.cell (array (RationalJet.ops.power [1] [z] i)) 0=_
  rw [powerList,cellAt]; rfl

def term (N c u h t i : ℕ) (raw : List Bool) :=
  let E := HermiteQuotient.computed N c u h t
  let Q := HermiteQuotient.quotient (degree u h t) raw E
  let z := point N c t
  BinaryRat.value (RationalHorner.compute E (BinaryRat.write z))*JetTape.cell Q i*power z i

variable {n : ℕ} {N c u h t i : Store n→ℕ} {raw : Store n→List Bool}

noncomputable def pointRoutine (alu : BinaryMagnitude.Sound) (D : Number N) (C : Number c) (T : Number t) :
    BinaryRat.Parts (fun s=>point (N s) (c s) (t s)) := by
  let off := BinaryInt.balance alu (BinaryNat.fromNumber alu C) (BinaryNat.fromNumber alu (remainder (plus C T) D))
  apply (BinaryRat.divInt alu off (BinaryInt.ofNat (BinaryNat.fromNumber alu D))).convert
  intro s; simp [point,slot,Rat.divInt_eq_div]

noncomputable def powerRoutine {z : Store n→ℚ} (alu : BinaryMagnitude.Sound) (Z : BinaryRat.Parts z) (I : Number i) :
    BinaryRat.Parts (fun s=>power (z s) (i s)) := by
  let xs : Routine (fun s=>array [z s]) := framedWord (constant 1) (framedWord Z.word (literal []))
  exact readCell alu (JetIteration.applyTo false alu xs I) (constant 0)

noncomputable def routine (alu : BinaryMagnitude.Sound) (D : Number N) (C : Number c) (U : Number u) (H : Number h)
    (T : Number t) (I : Number i) (X : Routine raw) :
    BinaryRat.Parts (fun s=>term (N s) (c s) (u s) (h s) (t s) (i s) (raw s)) := by
  let E := HermiteQuotient.weight alu D C U H T
  let Q := HermiteQuotient.routine alu (degreeWord U H T) X E
  let z := pointRoutine alu D C T
  exact BinaryRat.mul alu (BinaryRat.mul alu (RationalHorner.read alu E z) (readCell alu Q I)) (powerRoutine alu z I)

def AtOrigin := ∀{a : ℕ} (c t : Grid a) (u h : ℕ),
  RationalHorner.eval (point (2^(a+1)) c.val t.val) (RationalJet.localWeight (centeredGridRep c) u h t)=gridWeight (centeredGridRep c) u h t

theorem correct {a : ℕ} (frac : HermiteWeight.FractionSound) (alg : JetProduct.Sound) (add : JetUnits.Sound) (origin : AtOrigin)
    (c t : Grid a) (u M p i : ℕ) (data : ∀t : Grid a, ℕ→ZMod (2^nodePrecision u M p t)) (raw : List Bool)
    (read : ∀j<degree u ((3*M+u-1)/u) t.val, bitsValue (CoefficientList.field raw j)=((data t) j).val) :
    term (2^(a+1)) c.val u ((3*M+u-1)/u) t.val i raw=RationalJet.gridTerm c u M p data t i := by
  rw [term,HermiteQuotient.trueWeight frac alg add,HermiteQuotient.correct alg add c t _ _ _ _ read,
    RationalHorner.correct,BinaryRat.read,origin,cellAt,powerEq alg add,realPoint]; rfl

end Ssc.D1.HermiteTerm


