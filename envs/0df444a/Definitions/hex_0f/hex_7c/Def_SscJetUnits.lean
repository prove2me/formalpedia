-- Prove2me | Definitions.hex_0f.hex_7c.Def_SscJetUnits
-- name    : SscJetUnits
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:12:27.930477+00:00
-- url     : https://prove2.me/theorems/0f7cc177-3d72-5a40-9c09-65f781ef315a
-- title:
--   Unit shifts of rational polynomials
-- statement:
--   Uniform tape operations for adding the unit polynomial and subtracting a polynomial from one.

import Definitions.hex_75.hex_d2.Def_SscJetProduct

namespace Ssc.D1.JetUnits

open WordCode WordFunction WordRecords JetTape JetBounds

def oneAt (j : ℕ) : ℚ := if j=0 then 1 else 0
def signed (negate : Bool) (x : ℚ) : ℚ := if negate then -x else x
def unit (negate : Bool) (xs : List ℚ) := RationalJet.add [1] (if negate then xs.map Neg.neg else xs)
def adjust (negate : Bool) (raw : List Bool) :=
  CoefficientList.emit (max 1 (length raw)) (fun j=>BinaryRat.write (oneAt j+signed negate (JetTape.cell raw j)))

theorem single (j : ℕ) : JetTape.get [1] j=oneAt j := by cases j <;> simp [oneAt,JetTape.get]

theorem signGet (negate : Bool) (xs : List ℚ) (j : ℕ) :
    JetTape.get (if negate then xs.map Neg.neg else xs) j=signed negate (JetTape.get xs j) := by
  cases negate
  · rfl
  · simp only [signed,if_true,JetTape.get,List.getElem?_map]; cases xs[j]? <;> simp

theorem size (negate : Bool) (xs : List ℚ) : (unit negate xs).length=max 1 xs.length := by
  cases negate <;> simp [unit,addLen]

theorem correct (negate : Bool) (xs : List ℚ) : adjust negate (array xs)=array (unit negate xs) := by
  rw [adjust,arrayLength,←size negate xs]
  apply CoefficientList.exactTable
  intro j
  have eq := addGet [1] (if negate then xs.map Neg.neg else xs) j.val
  change JetTape.get (unit negate xs) j.val=_ at eq
  rw [single,signGet,show JetTape.get (unit negate xs) j.val=(unit negate xs)[j.val] by simp [JetTape.get,j.isLt]] at eq
  rw [cellAt,eq]

variable {n : ℕ} {x : Store n→List Bool} {j : Store n→ℕ}
noncomputable def digit (sound : BinaryMagnitude.Sound) (J : Number j) : BinaryRat.Parts (fun s=>oneAt (j s)) :=
  let val := whenTrue (eqTest J (constant 0)) (literal (BinaryRat.write 1)) (literal (BinaryRat.write 0))
  (BinaryRat.parse sound val).convert (fun s=>by by_cases h : j s=0 <;> simp [h,oneAt])

noncomputable def signPart {q : Store n→ℚ} (b : Bool) (Q : BinaryRat.Parts q) : BinaryRat.Parts (fun s=>signed b (q s)) := by
  cases b
  · exact Q
  · exact BinaryRat.neg Q

noncomputable def routine (sound : BinaryMagnitude.Sound) (negate : Bool) (X : Routine x) :
    Routine (fun s=>adjust negate (x s)) := by
  let j := WordFunction.size (argument (0:Fin (n+1)))
  let val := BinaryRat.add sound (digit sound j) (signPart negate (readCell sound (lift X) j))
  let n := larger (constant 1) (WordFunction.size (firstWord X))
  apply (make val n).convert
  intro s; simp only [Fin.cons_zero,Fin.tail_cons,lengthNat,adjust,length,CoefficientList.width]

def Sound := ∀(xs ys : List ℚ) (D : ℕ),
  (RationalJet.common D xs→RationalJet.common D ys→RationalJet.common D (RationalJet.add xs ys)) ∧
  RationalJet.mass (RationalJet.add xs ys)≤RationalJet.mass xs+RationalJet.mass ys

theorem negMass (xs : List ℚ) : RationalJet.mass (xs.map Neg.neg)=RationalJet.mass xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [RationalJet.mass,ih]

theorem growth (sound : Sound) {xs w} (h : Envelope xs w) (negate : Bool) : Envelope (unit negate xs) (w+1) := by
  obtain ⟨D,pos,bound,ok⟩ := h.bounded
  let z := if negate then xs.map Neg.neg else xs
  have den : RationalJet.common D z := by
    cases negate
    · exact ok
    · intro q hq
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hq
      simpa using ok v hv
  have mag : RationalJet.mass z=RationalJet.mass xs := by cases negate <;> simp [z,negMass]
  have alg := sound [1] z D
  have one : RationalJet.common D [1] := by simp [RationalJet.common]
  refine ⟨⟨D,pos,bound.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)),alg.1 one den⟩,?_⟩
  refine alg.2.trans ?_
  rw [mag,pow_succ]
  have a : (1:ℚ)≤2^w := one_le_pow₀ (by decide)
  simp only [RationalJet.mass,abs_one,add_zero]; linarith [h.norm]

end Ssc.D1.JetUnits


