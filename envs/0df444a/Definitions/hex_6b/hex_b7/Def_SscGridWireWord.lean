-- Prove2me | Definitions.hex_6b.hex_b7.Def_SscGridWireWord
-- name    : SscGridWireWord
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:30:13.352049+00:00
-- url     : https://prove2.me/theorems/6bb7337e-d313-5143-9dc6-6e5fac10f14f
-- title:
--   Construction of row and column port lists
-- statement:
--   Polynomial word programs assemble the global variable identifiers used in vertex queries.

import Definitions.hex_54.hex_4b.Def_SscGridPorts
import Definitions.hex_f0.hex_83.Def_SscWordArray

namespace Ssc.GridWireWord

open D1 WordCode WordFunction SetMask Segments GridPorts

variable {b : ℕ} {k : Store b→ℕ}

noncomputable def sumCode {f : Store b→ℕ→ℕ} (K : Number k)
    (F : Number (fun x : Store (b+1)=>f (Fin.tail x) (x 0).length)) :
    Number (fun x=>offset (f x) (k x)) :=
  (sumWords F K).convert (fun x=>by simp only [Fin.tail_cons,Fin.cons_zero,lengthNat,offset])

noncomputable def concatCode {f : Store b→ℕ→List Bool} (K : Number k)
    (F : Routine (fun x : Store (b+1)=>f (Fin.tail x) (x 0).length)) :
    Routine (fun x=>concat (k x) (f x)) :=
  (tabulate F K).convert (fun x=>by simp only [Fin.tail_cons,Fin.cons_zero,lengthNat,concat])

def field (n : ℕ) := (Ssc.unary n).flatMap symbolBits
def externalBits (x : List Bool) := (x.map bit).flatMap symbolBits
def rowWord (ids : List ℕ) (d : List Bool) :=
  field ids.length++ids.flatMap field++field d.length++externalBits d

theorem fieldEcho (k : ℕ) : field k=concat k (fun _=>[true,false])++[true,true] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have old : field (k+1)=[true,false]++field k := by simp [field,Ssc.unary,List.replicate_succ,symbolBits]
    rw [old,ih]
    simp only [concat,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
    rfl

noncomputable def writeField (K : Number k) : Routine (fun x=>field (k x)) :=
  (join (concatCode (f:=fun _ _=>[true,false]) K (literal [true,false])) (literal [true,true])).convert (fun x=>(fieldEcho _).symm)

noncomputable def writeBits {v : Store b→List Bool} (V : Routine v) : Routine (fun x=>externalBits (v x)) := by
  let j := headIndex b
  let B := whenTrue (SetMask.get (lift V) j) (literal [true,false]) (literal [false,true])
  apply (tabulate B (size V)).convert
  intro x
  simp only [Fin.tail_cons,Fin.cons_zero,lengthNat,externalBits,List.flatMap_map]
  let coefficient (v : Bool) := symbolBits (bit v)
  have same : (List.range (v x).length).map (atBit (v x))=v x := by
    apply List.ext_getElem
    · simp
    · intro i _ hi; simp [atList _ _ hi]
  conv_rhs => rw [←same]
  rw [List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  cases h : atBit (v x) i <;> rfl

abbrev WidthCode (f : List Bool→Widths) := ∀{b : ℕ} {d : Store b→List Bool} {p q : Store b→ℕ},
  Routine d→Number p→Number q→Number (fun x=>f (d x) (p x) (q x))

variable {f : List Bool→Widths} (W : WidthCode f)
variable {d : Store b→List Bool} {z p q : Store b→ℕ}

noncomputable def rowWidth (D : Routine d) (P : Number p) (Z : Number z) :
    Number (fun x=>rowSize (z x) (f (d x)) (p x)) := by
  exact sumCode (f:=fun x j=>f (d x) (p x) j) Z (W (lift D) (lift P) (headIndex b))

noncomputable def colWidth (D : Routine d) (Q : Number q) (Z : Number z) :
    Number (fun x=>offset (fun i=>f (d x) i (q x)) (z x)) := by
  exact sumCode (f:=fun x i=>f (d x) i (q x)) Z (W (lift D) (headIndex b) (lift Q))

noncomputable def rowOffset (D : Routine d) (Z : Number z) (P : Number p) :
    Number (fun x=>offset (rowSize (z x) (f (d x))) (p x)) :=
  sumCode (f:=fun x i=>rowSize (z x) (f (d x)) i) P (rowWidth W (lift D) (headIndex b) (lift Z))

noncomputable def startCode (D : Routine d) (Z : Number z) (P : Number p) (Q : Number q) :
    Number (fun x=>address (z x) (f (d x)) (p x) (q x)) :=
  plus (rowOffset W D Z P) (rowWidth W D P Q)

noncomputable def oneBlock (D : Routine d) (Z : Number z) (P : Number p) (Q : Number q) :
    Routine (fun x=>(unitSlots (z x) (f (d x)) (p x) (q x)).flatMap field) := by
  let start := startCode W D Z P Q
  apply (tabulate (writeField (plus (lift start) (headIndex b))) (W D P Q)).convert
  intro x; simp only [unitSlots,List.flatMap_map,Fin.tail_cons,Fin.cons_zero,lengthNat]

noncomputable def rowPorts (D : Routine d) (Z : Number z) (P : Number p) :
    Routine (fun x=>(row (z x) (f (d x)) (p x)).flatMap field) := by
  apply (tabulate (oneBlock W (lift D) (lift Z) (lift P) (headIndex b)) Z).convert
  intro x; simp only [row,concat,List.flatMap_assoc,Fin.tail_cons,Fin.cons_zero,lengthNat]

noncomputable def colPorts (D : Routine d) (Z : Number z) (Q : Number q) :
    Routine (fun x=>(column (z x) (f (d x)) (q x)).flatMap field) := by
  apply (tabulate (oneBlock W (lift D) (lift Z) (headIndex b) (lift Q)) Z).convert
  intro x; simp only [column,concat,List.flatMap_assoc,Fin.tail_cons,Fin.cons_zero,lengthNat]

end Ssc.GridWireWord


