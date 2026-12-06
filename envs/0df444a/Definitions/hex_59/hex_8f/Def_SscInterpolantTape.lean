-- Prove2me | Definitions.hex_59.hex_8f.Def_SscInterpolantTape
-- name    : SscInterpolantTape
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:10:02.888895+00:00
-- url     : https://prove2.me/theorems/598f9291-9e8c-550d-ab12-25371efef603
-- title:
--   Initialize and run the tower interpolator from packed samples
-- statement:
--   Supply the arithmetic parameters from the modulus and derive the sample count from the packed point and value pairs.

import Definitions.hex_4c.hex_58.Def_SscSampleInterpolation
import Definitions.hex_ff.hex_1a.Def_SscTowerFunction
import Definitions.hex_e7.hex_b9.Def_SscCoefficientList

namespace Ssc.D1.InterpolantTape

open WordCode WordFunction WordProcedure WordRing CoefficientMachine

def core (w : List Bool) (p l : ℕ) (j : Fin 139) : List Bool :=
  match Wiring.lookup j CoefficientWires.table with
  | none => []
  | some i => TowerFunction.config w p l i

def values (w : List Bool) (p l : ℕ) (raw : List Bool) (j : Fin 32) : List Bool :=
  let width := l*(w.length*p)
  if j=0 then raw else if j=3 then natWord (raw.length/(2*width)) else if j=5 then natWord width else
  if j=6 then natWord p else if j=7 then natWord (w.length-1) else if j=8 then TowerFunction.config w p l 10 else []

def bank (w : List Bool) (p l : ℕ) (raw : List Bool) : Store ((139+32)+32) :=
  CoefficientMachine.join (CoefficientMachine.join (core w p l) (fun _=>[])) (values w p l raw)

def compute (w : List Bool) (p l : ℕ) (raw : List Bool) :=
  (InterpolationMachine.program tower).proc.result (bank w p l raw) (PivotTable.outer 139 6)

def primitive : Operation ((139+32)+32) ((139+32)+32) where
  input := Function.Embedding.refl _
  output := PivotTable.outer 139 6
  body := InterpolationMachine.program tower
  eval s := (InterpolationMachine.program tower).proc.result s (PivotTable.outer 139 6)
  polynomial := InterpolationMachine.polynomial tower
  correct _ := rfl

variable {n b : ℕ} {w x : Store n→List Bool} {p l : Store n→ℕ}

def joinRoutines {g : Store n→Store b} {h : Store n→Store 32}
    (G : ∀j,Routine (fun s=>g s j)) (H : ∀j,Routine (fun s=>h s j)) :
    ∀j,Routine (fun s=>CoefficientMachine.join (g s) (h s) j) := by
  intro j
  refine Fin.addCases (motive:=fun j=>Routine (fun s=>CoefficientMachine.join (g s) (h s) j)) ?_ ?_ j
  · intro i; exact (G i).convert (fun s=>(joinInternal (g s) (h s) i).symm)
  · intro i; exact (H i).convert (fun s=>(joinLocal (g s) (h s) i).symm)

def routine (W : Routine w) (P : Number p) (L : Number l) (X : Routine x) :
    Routine (fun s=>compute (w s) (p s) (l s) (x s)) := by
  let setup := fun i=>three (checked (TowerFunction.configure i)) W P L
  let registers (j : Fin 139) : Routine (fun s=>core (w s) (p s) (l s) j) := by
    cases eq : Wiring.lookup j CoefficientWires.table with
    | none => exact (literal []).convert (fun s=>by simp [core,eq])
    | some i => exact (setup i).convert (fun s=>by simp [core,eq,TowerFunction.config])
  let width := times L (times (size W) P)
  let count := WordFunction.quotient (size X) (times (constant 2) width)
  let slots (j : Fin 32) : Routine (fun s=>values (w s) (p s) (l s) (x s) j) := by
    by_cases a : j=0
    · exact X.convert (fun _=>by simp [values,a])
    by_cases b : j=3
    · exact count.convert (fun _=>by simp [values,a,b])
    by_cases c : j=5
    · exact width.convert (fun _=>by simp [values,a,b,c])
    by_cases d : j=6
    · exact P.convert (fun _=>by simp [values,a,b,c,d])
    by_cases e : j=7
    · exact (CoefficientList.pred (size W)).convert (fun _=>by simp [values,a,b,c,d,e])
    by_cases f : j=8
    · exact (setup 10).convert (fun _=>by simp [values,a,b,c,d,e,f,TowerFunction.config])
    exact (literal []).convert (fun _=>by simp [values,a,b,c,d,e,f])
  let blank : ∀_ : Fin 32,Routine (fun _ : Store n=>([] : List Bool)) := fun _=>literal []
  exact compose (f:=primitive.eval) (g:=fun j (s : Store n)=>bank (w s) (p s) (l s) (x s) j) (checked primitive)
    (joinRoutines (joinRoutines registers blank) slots)

theorem params {d k p} (w : Fin (d+1)→Bool) (raw : List Bool) :
    ∀j∈tower.settings,bank (List.ofFn w) (p+1) (k+1) raw (PivotTable.parameter j)=parameters d k (p+1) (RingCode.bitVector w) j := by
  intro j hj
  simp only [bank,PivotTable.parameter,PivotTable.bank,joinInternal]
  exact CoefficientWires.correct w _ _ (TowerFunction.ready ..) (fun i v eq=>by simp [core,eq]) j hj

theorem outer (w : List Bool) (p l : ℕ) (raw : List Bool) (j : WordPlan.Reg) :
    bank w p l raw (PivotTable.outer 139 j)=values w p l raw (Fin.castAdd 8 j) :=
  joinPublic .. 

theorem fields {d k p : ℕ} (w : Fin (d+1)→Bool) (valuesAt : (Fin (d+1)→Bool)→SampleBlock d k (p+1)) :
    let low := RingCode.bitVector (p:=p+1) w
    let enc := (TapeCodec.block d k (p+1)).write
    let raw := PivotTable.packed enc (InterpolationMachine.sampleRows low valuesAt)
    let s := bank (List.ofFn w) (p+1) (k+1) raw
    s (PivotTable.outer 139 0)=raw ∧ (s (PivotTable.outer 139 3)).length=2^(d+1) ∧
      (s (PivotTable.outer 139 5)).length=(k+1)*((d+1)*(p+1)) ∧ (s (PivotTable.outer 139 6)).length=p+1 ∧
      (s (PivotTable.outer 139 7)).length=d ∧ s (PivotTable.outer 139 8)=enc (RingCode.towerScalar low 1) := by
  let low := RingCode.bitVector (p:=p+1) w
  let enc := (TapeCodec.block d k (p+1)).write
  let rows := InterpolationMachine.sampleRows low valuesAt
  let raw := PivotTable.packed enc rows
  let width := (k+1)*((d+1)*(p+1))
  have fix (z : SampleBlock d k (p+1)) : (enc z).length=width :=
    Pointwise.length _ (Pointwise.length _ (fun x=>by simp [TapeCodec.residue])) z
  have count : raw.length=(2^(d+1))*(2*width) := by
    rw [show raw.length=rows.length*(2*width) from PivotTable.packLength enc fix rows]
    simp [rows,InterpolationMachine.sampleRows,(InterpolationMachine.allPoints (d+1)).2]
  have positive : 0<2*width := by dsimp [width]; positivity
  have one := (TowerFunction.ready (List.ofFn w) (p+1) (k+1)).unit
  simp only [List.length_ofFn] at one
  dsimp only
  rw [outer,outer,outer,outer,outer,outer]
  change raw=raw ∧ (natWord (raw.length/(2*((k+1)*((List.ofFn w).length*(p+1)))))).length=2^(d+1) ∧
    (natWord ((k+1)*((List.ofFn w).length*(p+1)))).length=width ∧ (natWord (p+1)).length=p+1 ∧
    (natWord ((List.ofFn w).length-1)).length=d ∧ TowerFunction.config (List.ofFn w) (p+1) (k+1) 10=enc (RingCode.towerScalar low 1)
  simp only [lengthNat,List.length_ofFn,count,Nat.add_sub_cancel,width,Nat.mul_div_cancel _ positive,true_and]
  exact one.trans (TowerWords.blockUnit low).symm

end Ssc.D1.InterpolantTape


