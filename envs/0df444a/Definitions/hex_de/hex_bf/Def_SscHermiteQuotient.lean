-- Prove2me | Definitions.hex_de.hex_bf.Def_SscHermiteQuotient
-- name    : SscHermiteQuotient
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:15:01.942601+00:00
-- url     : https://prove2.me/theorems/debff93f-b74a-5cf4-a27c-6bdbda4137ff
-- title:
--   Recover the quotient of Taylor coefficient lists
-- statement:
--   Lift residue samples to rationals and multiply by the geometric inverse of the local Hermite weight.

import Definitions.hex_ca.hex_2f.Def_SscHermiteWeight
import Definitions.hex_6e.hex_70.Def_SscWordInputs

namespace Ssc.D1.HermiteQuotient

open WordCode WordFunction WordRecords BinaryMagnitude JetTape

def inputArray (order : ℕ) (raw : List Bool) :=
  CoefficientList.emit order (fun j=>BinaryRat.write (bitsValue (CoefficientList.field raw j):ℚ))

def dataWord {p : ℕ} (order : ℕ) (data : ℕ→ZMod (2^p)) :=
  CoefficientList.table (ResidueFunction.write p) ((List.range order).map data)

theorem readData {p : ℕ} (order : ℕ) (data : ℕ→ZMod (2^p)) (i : ℕ) (hi : i<order) :
    bitsValue (CoefficientList.field (dataWord order data) i)=(data i).val := by
  have hk : i<((List.range order).map data).length := by simpa using hi
  rw [dataWord,CoefficientList.fieldTable,List.getElem?_eq_getElem hk]
  simpa only [Option.map_some,Option.getD_some,List.getElem_map,List.getElem_range] using valueEncoding p (data i)

theorem exactInput {p : ℕ} (order : ℕ) (data : ℕ→ZMod (2^p)) (raw : List Bool)
    (values : ∀i<order,bitsValue (CoefficientList.field raw i)=(data i).val) :
    inputArray order raw=array (RationalJet.inputJet order data) := by
  have len : (RationalJet.inputJet order data).length=order := by simp [RationalJet.inputJet]
  unfold inputArray array
  conv_lhs => arg 1; rw [←len]
  apply CoefficientList.exactTable
  intro j
  have hi : j.val<order := j.isLt.trans_le len.le
  rw [values j.val hi]
  simp [RationalJet.inputJet]

variable {n : ℕ} {order N c u h t : Store n→ℕ} {x y : Store n→List Bool}

noncomputable def inputRoutine (alu : Sound) (D : Number order) (X : Routine x) :
    Routine (fun s=>inputArray (order s) (x s)) := by
  let j := size (argument (0:Fin (n+1)))
  let q := BinaryRat.ofInt (BinaryInt.ofNat (BinaryNat.normalize alu (selectWord (tailWords (lift X)) j)))
  apply (make q D).convert
  intro s; simp only [inputArray,CoefficientList.field,PackingPair.index,Fin.cons_zero,Fin.tail_cons,lengthNat,Int.cast_natCast]

def quotient (d : ℕ) (raw w : List Bool) := JetProduct.evaluate (inputArray d raw) (JetIteration.eval true w d)

noncomputable def routine (alu : Sound) (D : Number order) (X : Routine x) (W : Routine y) :
    Routine (fun s=>quotient (order s) (x s) (y s)) :=
  JetIteration.multiply alu (inputRoutine alu D X) (JetIteration.applyTo true alu W D)

theorem correct {a p : ℕ} (alg : JetProduct.Sound) (add : JetUnits.Sound) (c t : Grid a) (u h : ℕ)
    (data : ℕ→ZMod (2^p)) (raw : List Bool)
    (values : ∀i<HermiteIndices.degree u h t.val,bitsValue (CoefficientList.field raw i)=(data i).val) :
    quotient (HermiteIndices.degree u h t.val) raw (array (RationalJet.localWeight (centeredGridRep c) u h t))=
      array (RationalJet.quotientJet (centeredGridRep c) u h t data) := by
  rw [quotient,exactInput _ _ _ values,JetIteration.correct alg add,JetProduct.correct alg]; rfl

def computed (N c u h t : ℕ) := HermiteWeight.weight ![natWord N,natWord c,natWord u,natWord h,natWord t]

noncomputable def weight (alu : Sound) (D : Number N) (C : Number c) (U : Number u) (H : Number h) (T : Number t) :
    Routine (fun s=>computed (N s) (c s) (u s) (h s) (t s)) := by
  let parts := Inputs.cons D (Inputs.cons C (Inputs.cons U (Inputs.cons H (Inputs.cons T Inputs.nil))))
  apply (parts.apply (HermiteWeight.build alu)).convert
  intro s; apply congrArg HermiteWeight.weight; funext j; fin_cases j <;> rfl

theorem trueWeight {a : ℕ} (frac : HermiteWeight.FractionSound) (alg : JetProduct.Sound) (add : JetUnits.Sound)
    (c t : Grid a) (u h : ℕ) :
    computed (2^(a+1)) c.val u h t.val=array (RationalJet.localWeight (centeredGridRep c) u h t) := by
  rw [computed,HermiteWeight.result frac alg add _ _ _ _ _ (Nat.two_pow_pos _),HermiteWeight.exactGrid]

end Ssc.D1.HermiteQuotient


