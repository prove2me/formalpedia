-- Prove2me | Definitions.hex_52.hex_5d.Def_SscHermiteCoordinate
-- name    : SscHermiteCoordinate
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:15:44.71402+00:00
-- url     : https://prove2.me/theorems/525d440f-c070-5d98-b1c5-20458a051650
-- title:
--   Recover one parent coefficient from the grid jets
-- statement:
--   Read the finite Taylor data, sum the Hermite terms over the active grid nodes and reduce the resulting rational to the target precision.

import Definitions.hex_ff.hex_3e.Def_SscHermiteTerm
import Definitions.hex_b7.hex_c9.Def_SscRationalSum
import Definitions.hex_d4.hex_49.Def_SscTotalResidue

namespace Ssc.D1.HermiteCoordinate

open WordCode WordFunction WordRecords JetTape HermiteIndices

def row (N c u h t : ℕ) (raw : List Bool) : ℚ :=
  (Finset.range (degree u h t)).sum (fun i=>HermiteTerm.term N c u h t i raw)

def total (N c u h : ℕ) (rows : List Bool) : ℚ :=
  (Finset.range N).sum (fun t=>if t=0 then 0 else row N c u h t (CoefficientList.field rows t))

variable {n : ℕ} {N c u h t p : Store n→ℕ} {x : Store n→List Bool}

noncomputable def rowRoutine (alu : BinaryMagnitude.Sound) (D : Number N) (C : Number c) (U : Number u)
    (H : Number h) (T : Number t) (X : Routine x) : BinaryRat.Parts (fun s=>row (N s) (c s) (u s) (h s) (t s) (x s)) := by
  let i := size (argument (0:Fin (n+1)))
  let term := HermiteTerm.routine alu (lift D) (lift C) (lift U) (lift H) (lift T) i (lift X)
  apply (RationalSum.routine alu (degreeWord U H T) term).convert
  intro s; simp only [row,Fin.cons_zero,Fin.tail_cons,lengthNat]

noncomputable def routine (alu : BinaryMagnitude.Sound) (D : Number N) (C : Number c) (U : Number u) (H : Number h)
    (P : Number p) (X : Routine x) :
    ResidueFunction.Encoded p (fun s=>rationalResidue (p s) (total (N s) (c s) (u s) (h s) (x s))) := by
  let t := size (argument (0:Fin (n+1)))
  let data := selectWord (tailWords (lift X)) t
  let val := rowRoutine alu (lift D) (lift C) (lift U) (lift H) t data
  let selected := whenTrue (eqTest t (constant 0)) (literal (BinaryRat.write 0)) val.word
  let group := RationalSum.routine alu D (BinaryRat.parse alu selected)
  apply TotalResidue.rational alu P (group.convert ?_)
  intro s
  apply Finset.sum_congr rfl; intro j _
  by_cases e : j=0 <;> simp only [Fin.tail_cons,Fin.cons_zero,lengthNat,e,decide_true,decide_false,if_true,if_false,
    Bool.false_eq_true,BinaryRat.read,total,CoefficientList.field,PackingPair.index]

def rows {a : ℕ} (u h : ℕ) (v : Grid a→ℕ) (data : ∀t : Grid a,ℕ→ZMod (2^v t)) :=
  CoefficientList.table id ((List.range (2^(a+1))).map (fun (j : ℕ)=>
    let t : Grid a := j
    HermiteQuotient.dataWord (degree u h t.val) (data t)))

theorem fieldRange (n : ℕ) (f : ℕ→List Bool) (j : ℕ) (hi : j<n) :
    CoefficientList.field (CoefficientList.table id ((List.range n).map f)) j=f j := by
  have valid : j<((List.range n).map f).length := by simpa using hi
  rw [CoefficientList.fieldTable,List.getElem?_eq_getElem valid]
  simp

theorem atRow {a : ℕ} (u h : ℕ) (v : Grid a→ℕ) (data : ∀t : Grid a,ℕ→ZMod (2^v t)) (t : Grid a) :
    CoefficientList.field (rows u h v data) t.val=HermiteQuotient.dataWord (degree u h t.val) (data t) := by
  unfold rows
  rw [fieldRange _ _ _ t.val_lt]
  exact congrArg (fun j : Grid a=>HermiteQuotient.dataWord (degree u h j.val) (data j)) (ZMod.natCast_zmod_val t)

theorem gridSum {a : ℕ} (f : Grid a→ℚ) :
    (Finset.range (2^(a+1))).sum (fun j=>f (j:Grid a))=Finset.univ.sum f := by
  let e : Fin (2^(a+1))≃Grid a :=
    ⟨fun j=>(j.val:Grid a),fun t=>⟨t.val,t.val_lt⟩,fun j=>Fin.ext (ZMod.val_natCast_of_lt j.isLt),fun t=>ZMod.natCast_zmod_val t⟩
  rw [←Fin.sum_univ_eq_sum_range (fun j=>f (j:Grid a)) (2^(a+1))]
  exact Fintype.sum_equiv e _ _ (fun _=>rfl)

theorem correct {a : ℕ} (frac : HermiteWeight.FractionSound) (alg : JetProduct.Sound) (add : JetUnits.Sound)
    (origin : HermiteTerm.AtOrigin) (c : Grid a) (u M p : ℕ)
    (data : ∀t : Grid a,ℕ→ZMod (2^nodePrecision u M p t)) (raw : List Bool)
    (read : ∀ (t : Grid a) (i : ℕ),i<degree u ((3*M+u-1)/u) t.val →
      bitsValue (CoefficientList.field (CoefficientList.field raw t.val) i)=(data t i).val) :
    rationalResidue p (total (2^(a+1)) c.val u ((3*M+u-1)/u) raw)=RationalJet.recover u M p (centeredGridRep c) data := by
  classical
  let h := (3*M+u-1)/u
  let r := fun t : Grid a=>(Finset.range (degree u h t.val)).sum (RationalJet.gridTerm c u M p data t)
  let f := fun t : Grid a=>if t=0 then (0:ℚ) else r t
  let active := (Finset.univ.erase (0:Grid a)).filter (fun t=>0<degree u h t.val)
  change rationalResidue p (total (2^(a+1)) c.val u h raw)=rationalResidue p (active.sum r)
  apply congrArg (rationalResidue p)
  calc
    _=(Finset.range (2^(a+1))).sum (fun j=>f (j:Grid a)) := by
      apply Finset.sum_congr rfl
      intro j mem
      have val : (j:Grid a).val=j := ZMod.val_natCast_of_lt (Finset.mem_range.mp mem)
      have zero : (j:Grid a)=0 ↔ j=0 := ⟨fun e=>by simpa only [val,ZMod.val_zero] using congrArg ZMod.val e,
        fun e=>by simp [e]⟩
      by_cases e : j=0
      · simp [e,f]
      · simp only [f,zero,e,if_false,row,r,val]
        apply Finset.sum_congr rfl; intro i _
        have eq := HermiteTerm.correct frac alg add origin c (j:Grid a) u M p i data (CoefficientList.field raw (j:Grid a).val) (read (j:Grid a))
        simpa only [val] using eq
    _=Finset.univ.sum f := gridSum f
    _=active.sum r := by
      rw [←Fintype.sum_ite_mem active r]
      apply Finset.sum_congr rfl
      intro t _
      by_cases e : t=0
      · simp [active,f,e]
      · by_cases pos : 0<degree u h t.val
        · simp [active,f,e,pos]
        · have zero : degree u h t.val=0 := by omega
          simp [active,f,e,zero,r]

end Ssc.D1.HermiteCoordinate


