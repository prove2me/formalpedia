-- Prove2me | solution 1 for ssc_d1_grid_coefficients
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:34.657109+00:00
-- url     : https://prove2.me/submissions/979bc5c2-af42-474a-a43d-c760b2169f9b

import Definitions.hex_f8.hex_82.Def_SscGridEvaluation
namespace GridListProof
open Ssc.D1
open Ssc.D1.RingCode

private theorem addInts (xs ys : List ℤ) :
    readPolynomial (fun i : ℤ => (i:ℚ)) (addCoefficients integerCode xs ys)=
      readPolynomial (fun i : ℤ => (i:ℚ)) xs+readPolynomial (fun i : ℤ => (i:ℚ)) ys := by
  induction xs generalizing ys with
  | nil => simp [addCoefficients,readPolynomial]
  | cons x xs ih =>
    cases ys with
    | nil => simp [addCoefficients,readPolynomial]
    | cons y ys => simp [addCoefficients,readPolynomial,integerCode,ih]; ring

private theorem scaleInts (a : ℤ) (xs : List ℤ) :
    readPolynomial (fun i : ℤ => (i:ℚ)) (xs.map (a*·))=
      Polynomial.C (a:ℚ)*readPolynomial (fun i : ℤ => (i:ℚ)) xs := by
  induction xs with
  | nil => simp [readPolynomial]
  | cons x xs ih =>
    simp only [List.map_cons,readPolynomial,Int.cast_mul,map_mul,ih]
    ring

private theorem scaleRationals (a : ℚ) (xs : List ℤ) :
    readPolynomial id (xs.map (fun x : ℤ => a*(x:ℚ)))=Polynomial.C a*readPolynomial (fun i : ℤ => (i:ℚ)) xs := by
  induction xs with
  | nil => simp [readPolynomial]
  | cons x xs ih => simp only [List.map_cons,readPolynomial,id_eq,map_mul,ih]; ring

private theorem linear (b m : ℤ) (xs : List ℤ) :
    readPolynomial (fun i : ℤ => (i:ℚ)) (multiplyLinear b m xs)=
      (Polynomial.C (b:ℚ)+Polynomial.C (m:ℚ)*Polynomial.X)*readPolynomial (fun i : ℤ => (i:ℚ)) xs := by
  unfold multiplyLinear
  rw [addInts,readPolynomial,scaleInts,scaleInts]
  simp only [Int.cast_zero,map_zero,zero_add]
  ring

private theorem gridProduct {M : Type} [CommMonoid M] {a : ℕ} (g : Grid a → M) :
    (Finset.range (2^(a+1))).prod (fun j => g (j:Grid a))=Finset.univ.prod g := by
  let e : Fin (2^(a+1)) ≃ Grid a := {
    toFun := fun j => (j.val:Grid a)
    invFun := fun j => ⟨j.val,j.val_lt⟩
    left_inv := fun j => Fin.ext (ZMod.val_natCast_of_lt j.isLt)
    right_inv := fun j => ZMod.natCast_zmod_val j }
  rw [←Fin.prod_univ_eq_prod_range (fun j => g (j:Grid a)) (2^(a+1))]
  exact Fintype.prod_equiv e _ g (fun _ => rfl)

private theorem numerator {a : ℕ} (t r : Grid a) :
    readPolynomial (fun i : ℤ => (i:ℚ)) (gridNumerator t r)=(shiftedNumerator t r).map (Int.castRingHom ℚ) := by
  let f := fun q : Grid a => Polynomial.C (((t.val:ℤ)-q.val:ℤ):ℚ)+Polynomial.C (((2:ℤ)^(a+1):ℤ):ℚ)*Polynomial.X
  let g := fun q : Grid a => if q=r then 1 else f q
  let step := fun (j : ℕ) (xs : List ℤ) =>
    let q := (j:Grid a)
    if q=r then xs else multiplyLinear ((t.val:ℤ)-q.val) ((2:ℤ)^(a+1)) xs
  have folder (js : List ℕ) : readPolynomial (fun i : ℤ => (i:ℚ)) (js.foldr step [1])=(js.map (fun j : ℕ => g (j:Grid a))).prod := by
    induction js with
    | nil => simp [readPolynomial]
    | cons j js ih =>
      rw [List.foldr_cons,List.map_cons,List.prod_cons]
      by_cases h : (j:Grid a)=r
      · have same (ys) : step j ys=ys := if_pos h
        rw [same,show g (j:Grid a)=1 from if_pos h,one_mul,ih]
      · have same (ys) : step j ys=multiplyLinear ((t.val:ℤ)-(j:Grid a).val) (2^(a+1)) ys := if_neg h
        rw [same,show g (j:Grid a)=f (j:Grid a) from if_neg h,linear,ih]
  have series := folder (List.range (2^(a+1)))
  rw [←List.prod_toFinset _ List.nodup_range,List.toFinset_range,gridProduct] at series
  change readPolynomial (fun i : ℤ => (i:ℚ)) ((List.range (2^(a+1))).foldr step [1])=_
  rw [series,←Finset.prod_erase_mul _ g (Finset.mem_univ r),show g r=1 by simp [g],mul_one]
  unfold shiftedNumerator
  rw [Polynomial.map_prod]
  apply Finset.prod_congr rfl
  intro q hq
  rw [show g q=f q from if_neg (Finset.ne_of_mem_erase hq)]
  unfold f
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,Int.coe_castRingHom,
    Nat.cast_pow,Nat.cast_ofNat]

end GridListProof

theorem solution {a : ℕ} (center shift r : Ssc.D1.Grid a) :
    Ssc.D1.RingCode.readPolynomial id (Ssc.D1.gridCoefficients center shift r)=
      Ssc.D1.shiftedWeight center (center+shift) r := by
  unfold Ssc.D1.gridCoefficients Ssc.D1.shiftedWeight
  rw [GridListProof.scaleRationals,GridListProof.numerator]
