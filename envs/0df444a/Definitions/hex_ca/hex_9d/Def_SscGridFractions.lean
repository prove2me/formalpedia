-- Prove2me | Definitions.hex_ca.hex_9d.Def_SscGridFractions
-- name    : SscGridFractions
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:10:46.105676+00:00
-- url     : https://prove2.me/theorems/ca9d0292-5587-5104-9576-a382b33ca28b
-- title:
--   Numerator and derivative for the grid weights
-- statement:
--   Extracts the derivative as a constant coefficient and constructs the entire table of reduced rational weight coefficients.

import Definitions.hex_1b.hex_b8.Def_SscGridConstruction

namespace Ssc.D1.GridFractions

open WordCode WordCode.WordFunction WordCode.WordRecords CoefficientList

theorem constantTerm (N c : ℕ) (ls : List ℕ) :
    get 0 (ls.foldr (factor N c c) [1]) 0=
      (ls.map (fun j=>if j=c then (1:ℤ) else (c:ℤ)-j)).prod := by
  induction ls with
  | nil => rfl
  | cons j js ih =>
    simp only [List.foldr_cons,List.map_cons,List.prod_cons,factor]
    by_cases h : j=c
    · simp [h,ih]
    · simp [h,linearAt,ih]

theorem derivative {a : ℕ} (c : Grid a) : get 0 (stages (2^(a+1)) c.val c.val (2^(a+1))) 0=derivativeAt c := by
  classical
  let N := 2^(a+1)
  let e : Fin N ≃ Grid a := {
    toFun := fun j=>(j.val:Grid a)
    invFun := fun j=>⟨j.val,j.val_lt⟩
    left_inv := fun j=>Fin.ext (ZMod.val_natCast_of_lt j.isLt)
    right_inv := fun j=>ZMod.natCast_zmod_val j }
  let f := fun j : ℕ=>if j=c.val then (1:ℤ) else (c.val:ℤ)-j
  let g := fun j : Grid a=>if j=c then (1:ℤ) else (c.val:ℤ)-j.val
  rw [stages,composition,constantTerm,←List.prod_toFinset _ List.nodup_range,List.toFinset_range]
  change (Finset.range N).prod f=_
  rw [←Fin.prod_univ_eq_prod_range f N]
  have all : Finset.univ.prod (fun j : Fin N=>f j.val)=Finset.univ.prod g := by
    apply Fintype.prod_equiv e _ g; intro j
    have v : (e j).val=j.val := ZMod.val_natCast_of_lt j.isLt
    have eq : e j=c ↔ j.val=c.val := ⟨fun h=>v.symm.trans (congrArg ZMod.val h),fun h=>ZMod.val_injective _ (v.trans h)⟩
    simp only [f,g,eq,v]
  rw [all,←Finset.prod_erase_mul _ g (Finset.mem_univ c),show g c=1 by simp [g],mul_one]
  apply Finset.prod_congr rfl; intro j hj; exact if_neg (Finset.ne_of_mem_erase hj)

def entries (nums denom : List Bool) := emit (width nums) (fun i=>BinaryRat.write (Rat.divInt (coefficient nums i) (coefficient denom 0)))

theorem fractions (xs ys : List ℤ) : entries (table BinaryInt.write xs) (table BinaryInt.write ys)=
    table BinaryRat.write (xs.map (fun v=>Rat.divInt v (get 0 ys 0))) := by
  unfold entries; rw [widthTable]
  have length : xs.length=(xs.map (fun v=>Rat.divInt v (get 0 ys 0))).length := by simp
  rw [length]; apply exactTable; intro j
  have hj : j.val<xs.length := by simpa using j.isLt
  simp only [coeffTable,CoefficientList.get,List.getElem?_eq_getElem hj,Option.getD_some,List.getElem_map]

variable {n : ℕ} {x y : Store n→List Bool} {N c h r : Store n→ℕ}

noncomputable def divide (sound : BinaryMagnitude.Sound) (X : Routine x) (Y : Routine y) : Routine (fun s=>entries (x s) (y s)) := by
  let i := size (argument (0:Fin (n+1)))
  let numerator := integer sound (lift X) i
  let denominator := integer sound (lift Y) (constant 0)
  let part := BinaryRat.divInt sound numerator denominator
  let count := size (firstWord X)
  apply (framedWord count (writeArray part.word count)).convert
  intro s; simp only [entries,emit,width,Fin.cons_zero,Fin.tail_cons,lengthNat]

def compute (N c h r : ℕ) := entries (table BinaryInt.write (stages N ((c+h)%N) r N)) (table BinaryInt.write (stages N c c N))

noncomputable def generate (sound : BinaryMagnitude.Sound) (D : Number N) (C : Number c) (H : Number h) (R : Number r) :
    Routine (fun s=>compute (N s) (c s) (h s) (r s)) :=
  divide sound (GridConstruction.build sound D (remainder (plus C H) D) R) (GridConstruction.build sound D C C)

theorem correct {a : ℕ} (c h r : Grid a) :
    compute (2^(a+1)) c.val h.val r.val=table BinaryRat.write (gridCoefficients c h r) := by
  rw [compute,fractions,derivative,←ZMod.val_add,GridConstruction.numerator,gridCoefficients]
  apply congrArg (table BinaryRat.write)
  apply List.map_congr_left
  intro v _
  rw [Rat.divInt_eq_div,div_eq_mul_inv,mul_comm]

end Ssc.D1.GridFractions


