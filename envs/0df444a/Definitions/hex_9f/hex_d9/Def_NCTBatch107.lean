-- Prove2me | Definitions.hex_9f.hex_d9.Def_NCTBatch107
-- name    : NCTBatch107
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:25:51.898033+00:00
-- url     : https://prove2.me/theorems/9fd9ec33-32d4-5506-853e-f37ede93f494
-- title:
--   Elimination with coefficient certificates over the binary field
-- statement:
--   Binary elimination records a linear combination of the original rows for every resulting row. The coefficients certify the relations used when constructing the finite-field coordinate maps.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/LowDegree/BinaryGroupAlgebra.lean
--   Companion modules in the same revision include MIPRE.Foundations.LowDegree.BinaryLinear, MIPRE.Foundations.LowDegree.BinaryElimination, MIPRE.Foundations.LowDegree.BinaryBasisProg, MIPRE.Foundations.LowDegree.BinaryEchelon, MIPRE.Foundations.LowDegree.BinaryBasis.

import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.Data.List.Rotate
import Definitions.hex_15.hex_2e.Def_NCTBatch080
import Definitions.hex_37.hex_6d.Def_NCTBatch090
import Definitions.hex_94.hex_aa.Def_NCTSof01
import Definitions.hex_7b.hex_65.Def_NCTBatch086
import Definitions.hex_5e.hex_39.Def_NCTBatch039

/- MIPRE.Foundations.LowDegree.BinaryLinear -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/





section

/-! # Executable binary vector and matrix arithmetic -/

namespace MIPRE.LowDegree.BinaryLinear

open Cost Cost.PolyTimeFun

/-- Canonical binary scalar coordinates. -/
def bit (x : ZMod 2) : Bool := decide (x = 1)

@[simp] theorem ofBool_bit (x : ZMod 2) : ofBool (bit x) = x := by
  revert x
  decide

@[simp] theorem bit_ofBool (x : Bool) : bit (ofBool x) = x := by cases x <;> decide

theorem ofBool_injective : Function.Injective (ofBool : Bool → ZMod 2) := by
  intro a b h
  have := congrArg bit h
  simpa using this

theorem ofBool_xor (a b : Bool) :
    (ofBool (a ^^ b) : ZMod 2) = ofBool a + ofBool b := by
  cases a <;> cases b <;> decide

theorem ofBool_and (a b : Bool) :
    (ofBool (a && b) : ZMod 2) = ofBool a * ofBool b := by
  cases a <;> cases b <;> decide

def vectorBits {n : ℕ} (v : Fin n → ZMod 2) : BitStr := List.ofFn (fun i => bit (v i))

def matrixBits {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) : List BitStr :=
  List.ofFn (fun i => vectorBits (A i))

def dotStep (b : Bool) (p : Bool × Bool) : Bool := b ^^ (p.1 && p.2)

def dotBits (a b : BitStr) : Bool := (a.zip b).foldl dotStep false

theorem ofBool_fold_dotStep (l : List (Bool × Bool)) (b : Bool) :
    (ofBool (l.foldl dotStep b) : ZMod 2) =
      ofBool b + (l.map (fun p => (ofBool p.1 : ZMod 2) * ofBool p.2)).sum := by
  induction l generalizing b with
  | nil => simp
  | cons p l ih =>
    rw [List.foldl_cons, ih]
    simp only [dotStep, ofBool_xor, ofBool_and, List.map_cons, List.sum_cons]
    ring

theorem ofBool_dotBits (a b : BitStr) :
    (ofBool (dotBits a b) : ZMod 2) =
      ((a.zip b).map (fun p => (ofBool p.1 : ZMod 2) * ofBool p.2)).sum := by
  rw [dotBits, ofBool_fold_dotStep]
  simp [ofBool]

theorem zip_vectorBits {n : ℕ} (v w : Fin n → ZMod 2) :
    (vectorBits v).zip (vectorBits w) = List.ofFn (fun i => (bit (v i), bit (w i))) := by
  apply List.ext_getElem
  · simp [vectorBits]
  · intro i hi hj
    simp [vectorBits]

/-- The raw parity circuit computes the exact binary dot product. -/
theorem dotBits_vectorBits {n : ℕ} (v w : Fin n → ZMod 2) :
    dotBits (vectorBits v) (vectorBits w) = bit (∑ i, v i * w i) := by
  apply ofBool_injective
  rw [ofBool_dotBits, zip_vectorBits, ofBool_bit]
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_apply, ofBool_bit]

/-- A matrix is represented by its rows. -/
def applyBits (A : List BitStr) (v : BitStr) : BitStr := A.map (fun r => dotBits r v)

/-- Executable matrix application agrees with the usual binary matrix-vector product. -/
theorem applyBits_matrixBits {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (v : Fin n → ZMod 2) :
    applyBits (matrixBits A) (vectorBits v) = vectorBits (A.mulVec v) := by
  simp only [applyBits, matrixBits, List.map_ofFn, vectorBits]
  apply congrArg List.ofFn
  funext i
  exact dotBits_vectorBits (A i) v

noncomputable def dotStepProg : PolyTimeFun (Bool × Bool × Bool) Bool :=
  let t := ite (fst.comp snd) (snd.comp snd) (const false)
  congr (ite fst (ite t (const false) (const true)) t)
    (fun p => dotStep p.1 p.2) (by
      rintro ⟨b, c, d⟩
      cases b <;> cases c <;> cases d <;> rfl)

/-- The parity dot product is one uniform ambient program. -/
noncomputable def dotBitsProg : PolyTimeFun (BitStr × BitStr) Bool :=
  let scan := foldlAdd dotStepProg 3 (by
    intro s a
    have hb : esize (dotStepProg (s, a)) ≤ 3 := by
      generalize dotStepProg (s, a) = b
      cases b <;> decide
    simp only [Polynomial.eval_ofNat]
    omega)
  congr (scan.comp (zip.pair (const false))) (fun p => dotBits p.1 p.2)
    (by intro p; rfl)

@[simp] theorem dotBitsProg_apply (a b : BitStr) : dotBitsProg (a, b) = dotBits a b := rfl

/-- Binary matrix application is polynomial-time on arbitrary raw row lists. -/
noncomputable def applyBitsProg : PolyTimeFun (List BitStr × BitStr) BitStr :=
  congr (mapWith dotBitsProg) (fun p => applyBits p.1 p.2) (by intro p; rfl)

@[simp] theorem applyBitsProg_apply (A : List BitStr) (v : BitStr) :
    applyBitsProg (A, v) = applyBits A v := rfl


/-- Coordinatewise XOR computes binary vector addition. -/
theorem xorBits_vectorBits {n : ℕ} (v w : Fin n → ZMod 2) :
    BinaryPolynomial.xorBits (vectorBits v) (vectorBits w) = vectorBits (v + w) := by
  apply List.ext_getElem
  · simp [BinaryPolynomial.xorBits, vectorBits]
  · intro i hi hj
    simp only [BinaryPolynomial.xorBits, vectorBits, List.getElem_zipWith, List.getElem_ofFn]
    apply ofBool_injective
    simp [ofBool_xor]

/-- The number of columns is explicit; short raw rows are padded with zero. -/
def transposeBits (n : ℕ) (A : List BitStr) : List BitStr :=
  (List.range n).map (fun j => A.map (fun r => r.getD j false))

/-- Raw transposition agrees with typed matrix transposition. -/
theorem transposeBits_matrixBits {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    transposeBits n (matrixBits A) = matrixBits A.transpose := by
  apply List.ext_getElem
  · simp [transposeBits, matrixBits]
  · intro j hj hj'
    have hjn : j < n := by simpa [transposeBits] using hj
    simp only [transposeBits, List.getElem_map, List.getElem_range, matrixBits,
      List.getElem_ofFn]
    apply List.ext_getElem
    · simp [vectorBits]
    · intro i hi hi'
      have him : i < m := by simpa using hi
      simp [vectorBits, List.getD_eq_getElem?_getD, hjn, him]

/-- A rectangular matrix product with an explicit output width. -/
def mulBits (n : ℕ) (A B : List BitStr) : List BitStr :=
  A.map (fun r => applyBits (transposeBits n B) r)

/-- The executable matrix product is the ordinary product over the binary field. -/
theorem mulBits_matrixBits {m n r : ℕ}
    (A : Matrix (Fin m) (Fin r) (ZMod 2)) (B : Matrix (Fin r) (Fin n) (ZMod 2)) :
    mulBits n (matrixBits A) (matrixBits B) = matrixBits (A * B) := by
  rw [mulBits, transposeBits_matrixBits]
  simp only [matrixBits, List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  change applyBits (matrixBits B.transpose) (vectorBits (A i)) = vectorBits ((A * B) i)
  rw [applyBits_matrixBits]
  congr 1
  funext j
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

noncomputable def columnProg : PolyTimeFun (ℕ × List BitStr) BitStr :=
  (mapWith ((SAT.ArrayProg.getD false).comp (snd.pair fst))).comp (snd.pair fst)

/-- Transposition is polynomial-time in the rows and the unary column count. -/
noncomputable def transposeBitsProg : PolyTimeFun (Unary × List BitStr) (List BitStr) :=
  congr ((mapWith columnProg).comp
    ((SAT.range'P.comp ((const 0).pair fst)).pair snd))
    (fun p => transposeBits p.1.length p.2) (by
      intro p
      simp only [comp_apply, mapWith_apply, pair_apply, fst_apply, snd_apply,
        SAT.range'P_apply, const_apply]
      change (List.range' 0 p.1.length).map (fun j => p.2.map (fun r => r.getD j false)) = _
      rw [← List.range_eq_range']
      rfl)

@[simp] theorem transposeBitsProg_apply (u : Unary) (A : List BitStr) :
    transposeBitsProg (u, A) = transposeBits u.length A := rfl

/-- Matrix multiplication is globally polynomial-time in its raw inputs. -/
noncomputable def mulBitsProg :
    PolyTimeFun (Unary × List BitStr × List BitStr) (List BitStr) :=
  congr ((mapWith (applyBitsProg.comp (snd.pair fst))).comp
    ((fst.comp snd).pair (transposeBitsProg.comp (fst.pair (snd.comp snd)))))
    (fun p => mulBits p.1.length p.2.1 p.2.2) (by intro p; rfl)

@[simp] theorem mulBitsProg_apply (u : Unary) (A B : List BitStr) :
    mulBitsProg (u, A, B) = mulBits u.length A B := rfl

end MIPRE.LowDegree.BinaryLinear

end

/- MIPRE.Foundations.LowDegree.BinaryElimination -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-!
# Binary elimination with coefficient certificates

Each row carries both its vector and a coefficient vector describing that vector
in the original generating family. Reduction XORs both components together.
The program is uniformly polynomial-time even for malformed pivots and rows.
-/

namespace MIPRE.LowDegree.BinaryLinear

open Cost Cost.PolyTimeFun Polynomial

abbrev RawRow := BitStr × BitStr
abbrev RawPivot := ℕ × RawRow

def reduceStep (r : RawRow) (b : RawPivot) : RawRow :=
  if r.1.getD b.1 false then
    (BinaryPolynomial.xorBits r.1 b.2.1, BinaryPolynomial.xorBits r.2 b.2.2)
  else r

def reduceRows (b : List RawPivot) (r : RawRow) : RawRow := b.foldl reduceStep r

theorem reduceStep_width (r : RawRow) (b : RawPivot) :
    (reduceStep r b).1.length ≤ r.1.length ∧
    (reduceStep r b).2.length ≤ r.2.length := by
  unfold reduceStep
  split
  · simp only [BinaryPolynomial.length_xorBits]
    exact ⟨min_le_left _ _, min_le_left _ _⟩
  · exact ⟨le_rfl, le_rfl⟩

theorem reduceRows_width (b : List RawPivot) (r : RawRow) :
    (reduceRows b r).1.length ≤ r.1.length ∧
    (reduceRows b r).2.length ≤ r.2.length := by
  induction b generalizing r with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons p b ih =>
    obtain ⟨h₁, h₂⟩ := ih (reduceStep r p)
    obtain ⟨h₁', h₂'⟩ := reduceStep_width r p
    exact ⟨h₁.trans h₁', h₂.trans h₂'⟩

abbrev Row (n t : ℕ) := (Fin n → ZMod 2) × (Fin t → ZMod 2)
abbrev Pivot (n t : ℕ) := Fin n × Row n t

def rowBits {n t : ℕ} (r : Row n t) : RawRow := (vectorBits r.1, vectorBits r.2)

def pivotBits {n t : ℕ} (p : Pivot n t) : RawPivot := (p.1, rowBits p.2)

def typedReduceStep {n t : ℕ} (r : Row n t) (p : Pivot n t) : Row n t :=
  if r.1 p.1 = 1 then (r.1 + p.2.1, r.2 + p.2.2) else r

def typedReduce {n t : ℕ} (b : List (Pivot n t)) (r : Row n t) : Row n t :=
  b.foldl typedReduceStep r

theorem getD_vectorBits {n : ℕ} (v : Fin n → ZMod 2) (j : Fin n) :
    (vectorBits v).getD j false = bit (v j) := by
  simp [vectorBits]

/-- A raw XOR step is the corresponding operation on both typed vectors. -/
theorem reduceStep_rowBits {n t : ℕ} (r : Row n t) (p : Pivot n t) :
    reduceStep (rowBits r) (pivotBits p) = rowBits (typedReduceStep r p) := by
  unfold reduceStep pivotBits rowBits
  rw [getD_vectorBits]
  simp only [bit, decide_eq_true_eq, typedReduceStep]
  split_ifs
  · rw [xorBits_vectorBits, xorBits_vectorBits]
  · rfl

/-- The entire executable reduction agrees with typed binary elimination. -/
theorem reduceRows_rowBits {n t : ℕ} (b : List (Pivot n t)) (r : Row n t) :
    reduceRows (b.map pivotBits) (rowBits r) = rowBits (typedReduce b r) := by
  induction b generalizing r with
  | nil => rfl
  | cons p b ih =>
    change reduceRows (b.map pivotBits) (reduceStep (rowBits r) (pivotBits p)) = _
    rw [reduceStep_rowBits, ih]
    rfl

/-- A row carries a valid expression in a fixed original generating family. -/
def Represents {n t : ℕ} (L : (Fin t → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2))
    (r : Row n t) : Prop := L r.2 = r.1

theorem represents_typedReduceStep {n t : ℕ}
    (L : (Fin t → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2))
    (r : Row n t) (p : Pivot n t) (hr : Represents L r) (hp : Represents L p.2) :
    Represents L (typedReduceStep r p) := by
  unfold typedReduceStep
  split
  · change L (r.2 + p.2.2) = r.1 + p.2.1
    rw [map_add, hr, hp]
  · exact hr

/-- Reduction preserves the coefficient certificate in the original family. -/
theorem represents_typedReduce {n t : ℕ}
    (L : (Fin t → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2))
    (b : List (Pivot n t)) (r : Row n t) (hr : Represents L r)
    (hb : ∀ p ∈ b, Represents L p.2) : Represents L (typedReduce b r) := by
  induction b generalizing r with
  | nil => exact hr
  | cons p b ih =>
    exact ih _ (represents_typedReduceStep L r p hr (hb p (by simp)))
      (fun q hq => hb q (by simp [hq]))

noncomputable def reduceStepProg : PolyTimeFun (RawRow × RawPivot) RawRow :=
  let pivot := fst.comp snd
  let v := fst.comp fst
  let w := snd.comp fst
  let bv := fst.comp (snd.comp snd)
  let bw := snd.comp (snd.comp snd)
  congr (ite ((SAT.ArrayProg.getD false).comp (pivot.pair v))
    ((BinaryPolynomial.xorBitsProg.comp (v.pair bv)).pair
      (BinaryPolynomial.xorBitsProg.comp (w.pair bw))) fst)
    (fun p => reduceStep p.1 p.2) (by intro p; rfl)

theorem reduceStep_bounded : FoldBounded reduceStepProg (5 * X + 5) := by
  intro l r pre post _
  change esize (reduceRows pre r) ≤ _
  obtain ⟨hv, hw⟩ := reduceRows_width pre r
  have hv0 := length_le_esize_list r.1
  have hw0 := length_le_esize_list r.2
  have hsv := esize_bitStr_le (reduceRows pre r).1
  have hsw := esize_bitStr_le (reduceRows pre r).2
  have hs : esize r = esize r.1 + esize r.2 + 1 := rfl
  rw [esize_prod]
  grw [hsv, hsw, hv, hw, hv0, hw0]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X, esize_prod]
  omega

/-- Uniform, certificate-preserving binary elimination along a supplied pivot list. -/
noncomputable def reduceRowsProg : PolyTimeFun (List RawPivot × RawRow) RawRow :=
  congr (foldl reduceStepProg (5 * X + 5) reduceStep_bounded)
    (fun p => reduceRows p.1 p.2) (by intro p; rfl)

@[simp] theorem reduceRowsProg_apply (b : List RawPivot) (r : RawRow) :
    reduceRowsProg (b, r) = reduceRows b r := rfl

end MIPRE.LowDegree.BinaryLinear

end

/- MIPRE.Foundations.LowDegree.BinaryBasisProg -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Uniform construction of a binary pivot basis -/

namespace MIPRE.LowDegree.BinaryLinear

open Cost Cost.PolyTimeFun Polynomial

/-- First set bit, or the list length if the vector is zero. -/
def firstOne (v : BitStr) : ℕ := v.findIdx id

theorem firstOne_le (v : BitStr) : firstOne v ≤ v.length := List.findIdx_le_length

theorem firstOne_getD (v : BitStr) (h : firstOne v < v.length) :
    v.getD (firstOne v) false = true := by
  have hbit := List.findIdx_getElem (xs := v) (p := id) (w := h)
  change v[firstOne v]?.getD false = true
  rw [List.getElem?_eq_getElem h]
  exact hbit

theorem firstOne_getD_iff (v : BitStr) :
    v.getD (firstOne v) false = true ↔ firstOne v < v.length := by
  refine ⟨fun h => ?_, firstOne_getD v⟩
  by_contra hn
  have he : firstOne v = v.length := by have := firstOne_le v; omega
  simp [he, List.getD_eq_getElem?_getD] at h

noncomputable def firstOneStep : PolyTimeFun (ℕ × Bool) ℕ :=
  ite snd (const 0) (inc.comp fst)

theorem firstOne_fold (v : BitStr) :
    v.reverse.foldl firstOneStep.step 0 = firstOne v := by
  rw [List.foldl_reverse]
  induction v with
  | nil => rfl
  | cons b v ih =>
    change (if b then 0 else v.foldr (fun b n => firstOneStep (n, b)) 0 + 1) = _
    rw [ih]
    cases b <;> simp [firstOne, List.findIdx_cons]

/-- Finding a pivot scans the vector, without enumerating its binary magnitude. -/
noncomputable def firstOneProg : PolyTimeFun BitStr ℕ :=
  let scan := foldlAdd firstOneStep 4 (by
    intro n b
    change esize (if b then 0 else n + 1) ≤ _
    cases b
    · simpa only [Bool.false_eq_true, if_false, Polynomial.eval_ofNat] using esize_succ_le n
    · have hn := esize_pos n
      change 1 ≤ esize n + _
      omega)
  congr (scan.comp (reverse.pair (const 0))) firstOne firstOne_fold

@[simp] theorem firstOneProg_apply (v : BitStr) : firstOneProg v = firstOne v := rfl

/-- Reduce the candidate, then append it only when its remainder has a pivot. -/
def insertRow (b : List RawPivot) (r : RawRow) : List RawPivot :=
  let s := reduceRows b r
  let j := firstOne s.1
  if s.1.getD j false then b ++ [(j, s)] else b

noncomputable def insertRowProg : PolyTimeFun (List RawPivot × RawRow) (List RawPivot) :=
  let prepared : PolyTimeFun (List RawPivot × RawRow) (List RawPivot × RawRow) :=
    fst.pair reduceRowsProg
  let value : PolyTimeFun (List RawPivot × RawRow) BitStr := fst.comp snd
  let j := firstOneProg.comp value
  let test := (SAT.ArrayProg.getD false).comp (j.pair value)
  let row := j.pair snd
  congr ((ite test (append.comp (fst.pair (cons row (const [])))) fst).comp prepared)
    (fun p => insertRow p.1 p.2) (by intro p; rfl)

@[simp] theorem insertRowProg_apply (b : List RawPivot) (r : RawRow) :
    insertRowProg (b, r) = insertRow b r := rfl

/-- The new row's encoded size is bounded by the input row, independent of the
existing basis. This additive bound is the polynomial fold invariant. -/
theorem insertRow_size (b : List RawPivot) (r : RawRow) :
    esize (insertRow b r) ≤ esize b + 20 * esize r + 20 := by
  obtain ⟨hv, hw⟩ := reduceRows_width b r
  have hj := firstOne_le (reduceRows b r).1
  have hjn : Nat.size (firstOne (reduceRows b r).1) ≤ firstOne (reduceRows b r).1 :=
    Nat.size_le.mpr (Nat.lt_two_pow_self)
  have hjc := esize_nat_le (firstOne (reduceRows b r).1)
  have hvc := esize_bitStr_le (reduceRows b r).1
  have hwc := esize_bitStr_le (reduceRows b r).2
  have hv0 := length_le_esize_list r.1
  have hw0 := length_le_esize_list r.2
  have hr : esize r = esize r.1 + esize r.2 + 1 := rfl
  unfold insertRow
  dsimp only
  split
  · have he := esize_list_append b [(firstOne (reduceRows b r).1, reduceRows b r)]
    simp only [esize_list_cons, esize_list_nil, esize_prod] at he
    have hs : esize (reduceRows b r) =
        esize (reduceRows b r).1 + esize (reduceRows b r).2 + 1 := rfl
    omega
  · omega

/-- The complete forward elimination scan. -/
def basisRows (rows : List RawRow) : List RawPivot := rows.foldl insertRow []

/-- Uniform polynomial-time construction of a pivot basis with coefficient certificates. -/
noncomputable def basisRowsProg : PolyTimeFun (List RawRow) (List RawPivot) :=
  let scan := foldlAdd insertRowProg (20 * X + 20) (by
    intro b r
    simpa only [insertRowProg_apply, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X, Nat.add_assoc] using insertRow_size b r)
  congr (scan.comp ((PolyTimeFun.id _).pair (const []))) basisRows (by intro rows; rfl)

@[simp] theorem basisRowsProg_apply (rows : List RawRow) : basisRowsProg rows = basisRows rows := rfl

end MIPRE.LowDegree.BinaryLinear

end

/- MIPRE.Foundations.LowDegree.BinaryEchelon -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/






section

/-! # Triangular pivot bases and certified binary reduction -/

namespace MIPRE.LowDegree.BinaryLinear

variable {n t : ℕ}

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- In insertion order, each row has pivot one and every later row vanishes
at that pivot. Pivots need not be numerically ordered. -/
def IsPivotBasis : List (Pivot n t) → Prop
  | [] => True
  | p :: b => p.2.1 p.1 = 1 ∧ (∀ q ∈ b, q.2.1 p.1 = 0) ∧ IsPivotBasis b

theorem binary_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x
  decide

theorem typedReduceStep_pivot_zero (r : Row n t) (p : Pivot n t)
    (hp : p.2.1 p.1 = 1) : (typedReduceStep r p).1 p.1 = 0 := by
  rcases binary_eq_zero_or_one (r.1 p.1) with h | h
  · simp [typedReduceStep, h]
  · simp only [typedReduceStep, h, if_true, Pi.add_apply, hp]
    decide

theorem typedReduceStep_preserves_zero (r : Row n t) (p : Pivot n t) (j : Fin n)
    (hr : r.1 j = 0) (hp : p.2.1 j = 0) : (typedReduceStep r p).1 j = 0 := by
  unfold typedReduceStep
  split <;> simp [hr, hp]

theorem typedReduce_preserves_zero (b : List (Pivot n t)) (r : Row n t) (j : Fin n)
    (hr : r.1 j = 0) (hb : ∀ p ∈ b, p.2.1 j = 0) : (typedReduce b r).1 j = 0 := by
  induction b generalizing r with
  | nil => exact hr
  | cons p b ih =>
    exact ih _ (typedReduceStep_preserves_zero r p j hr (hb p (by simp)))
      (fun q hq => hb q (by simp [hq]))

/-- Reducing against a triangular basis zeros all of its pivot coordinates. -/
theorem typedReduce_pivots_zero (b : List (Pivot n t)) (hb : IsPivotBasis b)
    (r : Row n t) : ∀ p ∈ b, (typedReduce b r).1 p.1 = 0 := by
  induction b generalizing r with
  | nil => simp
  | cons p b ih =>
    intro q hq
    rcases List.mem_cons.mp hq with hqp | hq
    · subst q
      exact typedReduce_preserves_zero b (typedReduceStep r p) p.1
        (typedReduceStep_pivot_zero r p hb.1) hb.2.1
    · exact ih hb.2.2 (typedReduceStep r p) q hq

/-- A reduced nonzero row can be appended at any of its nonzero coordinates. -/
theorem IsPivotBasis.append_reduced {b : List (Pivot n t)} (hb : IsPivotBasis b)
    (r : Row n t) (j : Fin n) (hj : (typedReduce b r).1 j = 1) :
    IsPivotBasis (b ++ [(j, typedReduce b r)]) := by
  have hz := typedReduce_pivots_zero b hb r
  generalize typedReduce b r = s at hj hz ⊢
  induction b with
  | nil => exact ⟨hj, by simp, trivial⟩
  | cons p b ih =>
    refine ⟨hb.1, ?_, ih hb.2.2 (fun q hq => hz q (by simp [hq]))⟩
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact hb.2.1 q hq
    · obtain rfl := List.mem_singleton.mp hq
      exact hz p (by simp)

/-- The vector family extracted in insertion order. -/
def pivotVectors (b : List (Pivot n t)) : Fin b.length → (Fin n → ZMod 2) :=
  fun i => (b[i]).2.1

theorem pivotVectors_cons (p : Pivot n t) (b : List (Pivot n t)) :
    pivotVectors (p :: b) = Fin.cons p.2.1 (pivotVectors b) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

/-- Triangular pivots certify linear independence of the stored vectors. -/
theorem IsPivotBasis.linearIndependent {b : List (Pivot n t)} (hb : IsPivotBasis b) :
    LinearIndependent (ZMod 2) (pivotVectors b) := by
  induction b with
  | nil =>
    dsimp only [List.length_nil]
    exact linearIndependent_empty_type
  | cons p b ih =>
    rw [pivotVectors_cons]
    apply (linearIndependent_finCons (K := ZMod 2) (v := pivotVectors b) (x := p.2.1)).mpr
    refine ⟨ih hb.2.2, ?_⟩
    let π : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 := LinearMap.proj p.1
    have hs : Submodule.span (ZMod 2) (Set.range (pivotVectors b)) ≤ π.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact hb.2.1 b[i] (List.getElem_mem i.isLt)
    intro h
    have hz : p.2.1 p.1 = 0 := hs h
    rw [hb.1] at hz
    exact one_ne_zero hz

/-- A pivot basis contains at most the ambient dimension many rows. -/
theorem IsPivotBasis.length_le {b : List (Pivot n t)} (hb : IsPivotBasis b) :
    b.length ≤ n := by
  have h := hb.linearIndependent.fintype_card_le_finrank
  simpa using h

end MIPRE.LowDegree.BinaryLinear

end

/- MIPRE.Foundations.LowDegree.BinaryBasis -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Correctness of the effective binary basis construction -/

namespace MIPRE.LowDegree.BinaryLinear

variable {n t : ℕ}

/-- The program's pivot choice, applied to typed coordinate vectors. -/
def typedInsert (b : List (Pivot n t)) (r : Row n t) : List (Pivot n t) :=
  let s := typedReduce b r
  let j := firstOne (vectorBits s.1)
  if h : j < n then b ++ [(⟨j, h⟩, s)] else b

theorem vector_eq_zero_of_firstOne_ge (v : Fin n → ZMod 2)
    (h : ¬ firstOne (vectorBits v) < n) : v = 0 := by
  funext i
  rcases binary_eq_zero_or_one (v i) with hi | hi
  · exact hi
  · have hm : true ∈ vectorBits v := List.mem_ofFn.mpr ⟨i, by simp [bit, hi]⟩
    have hj := List.findIdx_lt_length_of_exists (xs := vectorBits v) (p := id)
      ⟨true, hm, rfl⟩
    exact False.elim (h (by simpa [firstOne, vectorBits] using hj))

theorem firstOne_vectorBits_one (v : Fin n → ZMod 2)
    (h : firstOne (vectorBits v) < n) : v ⟨firstOne (vectorBits v), h⟩ = 1 := by
  have hh := firstOne_getD (vectorBits v) (by simpa [vectorBits] using h)
  change (vectorBits v).getD (⟨firstOne (vectorBits v), h⟩ : Fin n) false = true at hh
  rw [getD_vectorBits] at hh
  simpa [bit] using hh

/-- Raw row insertion uses exactly the verified typed pivot rule. -/
theorem insertRow_pivotBits (b : List (Pivot n t)) (r : Row n t) :
    insertRow (b.map pivotBits) (rowBits r) = (typedInsert b r).map pivotBits := by
  unfold insertRow
  rw [reduceRows_rowBits]
  dsimp only [rowBits]
  by_cases h : firstOne (vectorBits (typedReduce b r).1) < n
  · have hh := firstOne_getD (vectorBits (typedReduce b r).1) (by simpa [vectorBits] using h)
    simp only [hh, if_pos rfl]
    simp only [typedInsert, h, dif_pos, List.map_append, List.map_cons, List.map_nil]
    rfl
  · have hh : (vectorBits (typedReduce b r).1).getD
        (firstOne (vectorBits (typedReduce b r).1)) false = false := by
      apply Bool.eq_false_iff.mpr
      intro ht
      exact h (by simpa [vectorBits] using (firstOne_getD_iff _).mp ht)
    simp only [hh, Bool.false_eq_true, if_false]
    simp [typedInsert, h]

/-- Insertion maintains the triangular pivot invariant. -/
theorem IsPivotBasis.typedInsert {b : List (Pivot n t)} (hb : IsPivotBasis b) (r : Row n t) :
    IsPivotBasis (typedInsert b r) := by
  unfold MIPRE.LowDegree.BinaryLinear.typedInsert
  dsimp only
  split
  · rename_i h
    exact hb.append_reduced r _ (firstOne_vectorBits_one _ h)
  · exact hb

/-- Forward elimination, with its vectors and coefficient certificates retained. -/
def typedBasis (rows : List (Row n t)) : List (Pivot n t) := rows.foldl typedInsert []

theorem fold_insertRow_pivotBits (rows : List (Row n t)) (b : List (Pivot n t)) :
    (rows.map rowBits).foldl insertRow (b.map pivotBits) =
      (rows.foldl typedInsert b).map pivotBits := by
  induction rows generalizing b with
  | nil => rfl
  | cons r rows ih =>
    simp only [List.map_cons, List.foldl_cons, insertRow_pivotBits, ih]

/-- The actual ambient program constructs precisely the typed binary basis. -/
theorem basisRowsProg_correct (rows : List (Row n t)) :
    basisRowsProg (rows.map rowBits) = (typedBasis rows).map pivotBits :=
  fold_insertRow_pivotBits rows []

theorem fold_typedInsert_isPivotBasis (rows : List (Row n t)) (b : List (Pivot n t))
    (hb : IsPivotBasis b) : IsPivotBasis (rows.foldl typedInsert b) := by
  induction rows generalizing b with
  | nil => exact hb
  | cons r rows ih => exact ih _ (hb.typedInsert r)

theorem typedBasis_isPivotBasis (rows : List (Row n t)) : IsPivotBasis (typedBasis rows) :=
  fold_typedInsert_isPivotBasis rows [] trivial

theorem typedBasis_linearIndependent (rows : List (Row n t)) :
    LinearIndependent (ZMod 2) (pivotVectors (typedBasis rows)) :=
  (typedBasis_isPivotBasis rows).linearIndependent

theorem typedBasis_length_le (rows : List (Row n t)) : (typedBasis rows).length ≤ n :=
  (typedBasis_isPivotBasis rows).length_le

/-- Adding a stored vector preserves membership in every subspace containing it. -/
theorem typedReduceStep_mem_iff (S : Submodule (ZMod 2) (Fin n → ZMod 2))
    (r : Row n t) (p : Pivot n t) (hp : p.2.1 ∈ S) :
    (typedReduceStep r p).1 ∈ S ↔ r.1 ∈ S := by
  unfold typedReduceStep
  split
  · constructor
    · intro h
      have hs := S.sub_mem h hp
      simpa using hs
    · intro h
      exact S.add_mem h hp
  · rfl

theorem typedReduce_mem_iff (S : Submodule (ZMod 2) (Fin n → ZMod 2))
    (b : List (Pivot n t)) (r : Row n t) (hb : ∀ p ∈ b, p.2.1 ∈ S) :
    (typedReduce b r).1 ∈ S ↔ r.1 ∈ S := by
  induction b generalizing r with
  | nil => rfl
  | cons p b ih =>
    change (typedReduce b (typedReduceStep r p)).1 ∈ S ↔ _
    rw [ih _ (fun q hq => hb q (by simp [hq])),
      typedReduceStep_mem_iff S r p (hb p (by simp))]

/-- Insertion preserves exactly the subspace generated by the old basis and new row. -/
theorem typedInsert_mem_iff (S : Submodule (ZMod 2) (Fin n → ZMod 2))
    (b : List (Pivot n t)) (r : Row n t) :
    (∀ p ∈ typedInsert b r, p.2.1 ∈ S) ↔ (∀ p ∈ b, p.2.1 ∈ S) ∧ r.1 ∈ S := by
  unfold typedInsert
  dsimp only
  split
  · rename_i hj
    constructor
    · intro h
      have hb : ∀ p ∈ b, p.2.1 ∈ S := fun p hp => h p (List.mem_append_left _ hp)
      refine ⟨hb, (typedReduce_mem_iff S b r hb).mp ?_⟩
      exact h (⟨firstOne (vectorBits (typedReduce b r).1), hj⟩, typedReduce b r)
        (List.mem_append_right _ (List.mem_singleton_self _))
    · rintro ⟨hb, hr⟩ p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact hb p hp
      · obtain rfl := List.mem_singleton.mp hp
        exact (typedReduce_mem_iff S b r hb).mpr hr
  · rename_i hn
    have hz := vector_eq_zero_of_firstOne_ge (typedReduce b r).1 hn
    constructor
    · intro hb
      refine ⟨hb, (typedReduce_mem_iff S b r hb).mp ?_⟩
      rw [hz]
      exact S.zero_mem
    · exact fun h => h.1

theorem fold_typedInsert_mem_iff (S : Submodule (ZMod 2) (Fin n → ZMod 2))
    (rows : List (Row n t)) (b : List (Pivot n t)) :
    (∀ p ∈ rows.foldl typedInsert b, p.2.1 ∈ S) ↔
      (∀ p ∈ b, p.2.1 ∈ S) ∧ (∀ r ∈ rows, r.1 ∈ S) := by
  induction rows generalizing b with
  | nil => simp
  | cons r rows ih =>
    rw [List.foldl_cons, ih, typedInsert_mem_iff]
    simp only [List.forall_mem_cons]
    tauto

/-- Output and input generate exactly the same binary subspace. -/
theorem typedBasis_mem_iff (S : Submodule (ZMod 2) (Fin n → ZMod 2))
    (rows : List (Row n t)) :
    (∀ p ∈ typedBasis rows, p.2.1 ∈ S) ↔ ∀ r ∈ rows, r.1 ∈ S := by
  simpa [typedBasis] using fold_typedInsert_mem_iff S rows []

def pivotSpan (b : List (Pivot n t)) : Submodule (ZMod 2) (Fin n → ZMod 2) :=
  Submodule.span (ZMod 2) {v | ∃ p ∈ b, p.2.1 = v}

def rowSpan (rows : List (Row n t)) : Submodule (ZMod 2) (Fin n → ZMod 2) :=
  Submodule.span (ZMod 2) {v | ∃ r ∈ rows, r.1 = v}

/-- The constructed independent vectors span the original family. -/
theorem typedBasis_span (rows : List (Row n t)) : pivotSpan (typedBasis rows) = rowSpan rows := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v ⟨p, hp, rfl⟩
    apply (typedBasis_mem_iff (rowSpan rows) rows).mpr _ p hp
    intro r hr
    exact Submodule.subset_span ⟨r, hr, rfl⟩
  · apply Submodule.span_le.mpr
    rintro v ⟨r, hr, rfl⟩
    apply (typedBasis_mem_iff (pivotSpan (typedBasis rows)) rows).mp _ r hr
    intro p hp
    exact Submodule.subset_span ⟨p, hp, rfl⟩

end MIPRE.LowDegree.BinaryLinear

end

/- MIPRE.Foundations.LowDegree.BinarySolve -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Solving binary linear systems with certified elimination -/

namespace MIPRE.LowDegree.BinaryLinear

open Cost Cost.PolyTimeFun

variable {n t : ℕ}

@[simp] theorem pivotSpan_nil : pivotSpan ([] : List (Pivot n t)) = ⊥ := by
  simp [pivotSpan]

theorem pivotSpan_cons (p : Pivot n t) (b : List (Pivot n t)) :
    pivotSpan (p :: b) = Submodule.span (ZMod 2) {p.2.1} ⊔ pivotSpan b := by
  have hs : {v | ∃ q ∈ p :: b, q.2.1 = v} =
      insert p.2.1 {v | ∃ q ∈ b, q.2.1 = v} := by
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, List.mem_cons]
    aesop
  unfold pivotSpan
  rw [hs, Submodule.span_insert]

/-- Within the span of a triangular basis, its pivot coordinates determine the vector. -/
theorem IsPivotBasis.eq_zero_of_pivots_zero {b : List (Pivot n t)} (hb : IsPivotBasis b)
    (v : Fin n → ZMod 2) (hv : v ∈ pivotSpan b) (hz : ∀ p ∈ b, v p.1 = 0) : v = 0 := by
  induction b generalizing v with
  | nil => simpa using hv
  | cons p b ih =>
    rw [pivotSpan_cons] at hv
    obtain ⟨a, ha, c, hc, hac⟩ := Submodule.mem_sup.mp hv
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp ha
    let π : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 := LinearMap.proj p.1
    have hs : pivotSpan b ≤ π.ker := by
      apply Submodule.span_le.mpr
      rintro w ⟨q, hq, rfl⟩
      exact hb.2.1 q hq
    have hc0 : c p.1 = 0 := hs hc
    have hr0 : r = 0 := by
      have he := congrFun hac p.1
      rw [← hr] at he
      simpa [hb.1, hc0, hz p (by simp)] using he
    rw [hr0, zero_smul] at hr
    have he : c = v := by simpa [← hr] using hac
    subst c
    exact ih hb.2.2 v hc (fun q hq => hz q (by simp [hq]))

/-- A member of the basis span reduces to zero. -/
theorem IsPivotBasis.reduce_eq_zero {b : List (Pivot n t)} (hb : IsPivotBasis b)
    (r : Row n t) (hr : r.1 ∈ pivotSpan b) : (typedReduce b r).1 = 0 := by
  apply hb.eq_zero_of_pivots_zero _ _ (typedReduce_pivots_zero b hb r)
  apply (typedReduce_mem_iff (pivotSpan b) b r _).mpr hr
  intro p hp
  exact Submodule.subset_span ⟨p, hp, rfl⟩

theorem represents_typedInsert
    (L : (Fin t → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2))
    (b : List (Pivot n t)) (r : Row n t)
    (hb : ∀ p ∈ b, Represents L p.2) (hr : Represents L r) :
    ∀ p ∈ typedInsert b r, Represents L p.2 := by
  unfold typedInsert
  dsimp only
  split
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact hb p hp
    · obtain rfl := List.mem_singleton.mp hp
      exact represents_typedReduce L b r hr hb
  · exact hb

theorem represents_fold_typedInsert
    (L : (Fin t → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2))
    (rows : List (Row n t)) (b : List (Pivot n t))
    (hb : ∀ p ∈ b, Represents L p.2) (hr : ∀ r ∈ rows, Represents L r) :
    ∀ p ∈ rows.foldl typedInsert b, Represents L p.2 := by
  induction rows generalizing b with
  | nil => exact hb
  | cons r rows ih =>
    exact ih _ (represents_typedInsert L b r hb (hr r (by simp)))
      (fun s hs => hr s (by simp [hs]))

/-- Every constructed basis row retains its expression in the original generating family. -/
theorem typedBasis_represents
    (L : (Fin t → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2))
    (rows : List (Row n t)) (hr : ∀ r ∈ rows, Represents L r) :
    ∀ p ∈ typedBasis rows, Represents L p.2 :=
  represents_fold_typedInsert L rows [] (by simp) hr

/-- The vector plus the image of its certificate is unchanged by reduction. -/
theorem typedReduceStep_error
    (L : (Fin t → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2))
    (r : Row n t) (p : Pivot n t) (hp : Represents L p.2) :
    (typedReduceStep r p).1 + L (typedReduceStep r p).2 = r.1 + L r.2 := by
  unfold typedReduceStep
  split
  · change (r.1 + p.2.1) + L (r.2 + p.2.2) = _
    rw [map_add, hp]
    have hz : p.2.1 + p.2.1 = 0 := by
      funext i
      exact CharTwo.add_self_eq_zero _
    calc
      (r.1 + p.2.1) + (L r.2 + p.2.1) = (r.1 + L r.2) + (p.2.1 + p.2.1) := by abel
      _ = r.1 + L r.2 := by rw [hz, add_zero]
  · rfl

theorem typedReduce_error
    (L : (Fin t → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2))
    (b : List (Pivot n t)) (r : Row n t) (hb : ∀ p ∈ b, Represents L p.2) :
    (typedReduce b r).1 + L (typedReduce b r).2 = r.1 + L r.2 := by
  induction b generalizing r with
  | nil => rfl
  | cons p b ih =>
    change (typedReduce b (typedReduceStep r p)).1 + L (typedReduce b (typedReduceStep r p)).2 = _
    rw [ih _ (fun q hq => hb q (by simp [hq])), typedReduceStep_error L r p (hb p (by simp))]

/-- Reducing a target with an initially zero certificate solves the original system. -/
theorem solve_certificate
    (L : (Fin t → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2))
    (b : List (Pivot n t)) (hb : IsPivotBasis b) (hrep : ∀ p ∈ b, Represents L p.2)
    (v : Fin n → ZMod 2) (hv : v ∈ pivotSpan b) :
    L (typedReduce b (v, 0)).2 = v := by
  have h := typedReduce_error L b (v, 0) hrep
  rw [hb.reduce_eq_zero (v, 0) hv, zero_add, map_zero, add_zero] at h
  exact h

def vectorValue (n : ℕ) (v : BitStr) : Fin n → ZMod 2 := fun i => ofBool (v.getD i false)

@[simp] theorem vectorValue_vectorBits (v : Fin n → ZMod 2) :
    vectorValue n (vectorBits v) = v := by
  funext i
  rw [vectorValue, getD_vectorBits, ofBool_bit]

/-- Solve using a supplied pivot basis; the certificate width is unary. -/
noncomputable def solveBitsProg : PolyTimeFun (Unary × List RawPivot × BitStr) BitStr :=
  snd.comp (reduceRowsProg.comp ((fst.comp snd).pair
    ((snd.comp snd).pair (replicate.comp (fst.pair (const false))))))

/-- Solver output is the canonical fixed-width encoding of its coefficient vector. -/
theorem solveBitsProg_encoding (b : List (Pivot n t)) (v : Fin n → ZMod 2) :
    solveBitsProg (unary t, b.map pivotBits, vectorBits v) =
      vectorBits (typedReduce b (v, 0)).2 := by
  have hz : List.replicate t false = vectorBits (0 : Fin t → ZMod 2) := by
    simp [vectorBits, bit]
  change (reduceRows (b.map pivotBits)
    (vectorBits v, List.replicate (unary t).length false)).2 = _
  rw [length_unary, hz]
  exact congrArg Prod.snd (reduceRows_rowBits b (v, 0))

/-- Correctness of the actual uniform binary solver on every target in the basis span. -/
theorem solveBitsProg_correct
    (L : (Fin t → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2))
    (b : List (Pivot n t)) (hb : IsPivotBasis b) (hrep : ∀ p ∈ b, Represents L p.2)
    (v : Fin n → ZMod 2) (hv : v ∈ pivotSpan b) :
    L (vectorValue t (solveBitsProg (unary t, b.map pivotBits, vectorBits v))) = v := by
  have hz : List.replicate t false = vectorBits (0 : Fin t → ZMod 2) := by
    simp [vectorBits, bit]
  change L (vectorValue t (reduceRows (b.map pivotBits)
    (vectorBits v, List.replicate (unary t).length false)).2) = v
  rw [length_unary, hz]
  change L (vectorValue t (reduceRows (b.map pivotBits) (rowBits (v, 0))).2) = v
  rw [reduceRows_rowBits]
  change L (vectorValue t (vectorBits (typedReduce b (v, 0)).2)) = v
  rw [vectorValue_vectorBits]
  exact solve_certificate L b hb hrep v hv

/-- Construct a basis and solve, all within one ambient polynomial-time program. -/
noncomputable def basisSolveProg : PolyTimeFun (Unary × List RawRow × BitStr) BitStr :=
  solveBitsProg.comp (fst.pair ((basisRowsProg.comp (fst.comp snd)).pair (snd.comp snd)))

theorem basisSolveProg_encoding (rows : List (Row n t)) (v : Fin n → ZMod 2) :
    basisSolveProg (unary t, rows.map rowBits, vectorBits v) =
      vectorBits (typedReduce (typedBasis rows) (v, 0)).2 := by
  change solveBitsProg (unary t, basisRowsProg (rows.map rowBits), vectorBits v) = _
  rw [basisRowsProg_correct, solveBitsProg_encoding]

/-- The program solves any consistent binary linear system with supplied generator coordinates. -/
theorem basisSolveProg_correct
    (L : (Fin t → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2))
    (rows : List (Row n t)) (hr : ∀ r ∈ rows, Represents L r)
    (v : Fin n → ZMod 2) (hv : v ∈ rowSpan rows) :
    L (vectorValue t (basisSolveProg (unary t, rows.map rowBits, vectorBits v))) = v := by
  change L (vectorValue t (solveBitsProg (unary t, basisRowsProg (rows.map rowBits), vectorBits v))) = v
  rw [basisRowsProg_correct]
  apply solveBitsProg_correct L _ (typedBasis_isPivotBasis rows) (typedBasis_represents L rows hr) v
  rwa [typedBasis_span]

end MIPRE.LowDegree.BinaryLinear

end

/- MIPRE.Foundations.LowDegree.BinaryMatrixSolve -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # A uniform solver for binary matrices -/

namespace MIPRE.LowDegree.BinaryLinear

open Cost Cost.PolyTimeFun

def unitBits (n j : ℕ) : BitStr := (List.range n).map (fun i => decide (i = j))

def identityBits (n : ℕ) : List BitStr := (List.range n).map (unitBits n)

theorem unitBits_eq_vectorBits {n : ℕ} (j : Fin n) :
    unitBits n j = vectorBits (Pi.single j 1 : Fin n → ZMod 2) := by
  apply List.ext_getElem
  · simp [unitBits, vectorBits]
  · intro i hi hj
    simp only [unitBits, vectorBits, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    by_cases he : i = j
    · simp [bit, Pi.single_apply, Fin.ext_iff, he]
    · simp [bit, Pi.single_apply, Fin.ext_iff, he]

theorem identityBits_eq_matrixBits (n : ℕ) :
    identityBits n = matrixBits (1 : Matrix (Fin n) (Fin n) (ZMod 2)) := by
  apply List.ext_getElem
  · simp [identityBits, matrixBits]
  · intro i hi hj
    have hin : i < n := by simpa [identityBits] using hi
    simp only [identityBits, matrixBits, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [unitBits_eq_vectorBits (⟨i, hin⟩ : Fin n)]
    congr 1
    funext j
    simp [Pi.single_apply, Matrix.one_apply, eq_comm]

noncomputable def unitBitsProg : PolyTimeFun (ℕ × Unary) BitStr :=
  congr ((mapWith SAT.ArrayProg.eqNat).comp
    ((SAT.range'P.comp ((const 0).pair snd)).pair fst))
    (fun p => unitBits p.2.length p.1) (by
      intro p
      simp only [comp_apply, pair_apply, mapWith_apply, SAT.ArrayProg.eqNat_apply,
        SAT.range'P_apply, fst_apply, snd_apply, const_apply, ← List.range_eq_range']
      rfl)

noncomputable def identityBitsProg : PolyTimeFun Unary (List BitStr) :=
  congr ((mapWith unitBitsProg).comp
    ((SAT.range'P.comp ((const 0).pair (PolyTimeFun.id _))).pair (PolyTimeFun.id _)))
    (fun u => identityBits u.length) (by
      intro u
      simp only [comp_apply, pair_apply, mapWith_apply, SAT.range'P_apply,
        fst_apply, snd_apply, id_apply, const_apply, ← List.range_eq_range']
      rfl)

/-- Attach the standard coordinate certificate to each supplied column. -/
def coordinateRows (columns : List BitStr) : List RawRow :=
  columns.zip (identityBits columns.length)

noncomputable def coordinateRowsProg : PolyTimeFun (List BitStr) (List RawRow) :=
  congr (zip.comp ((PolyTimeFun.id _).pair (identityBitsProg.comp length))) coordinateRows
    (by intro columns; change columns.zip (identityBits (unary columns.length).length) = _
        rw [length_unary]; rfl)

def columnRows {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) : List (Row m n) :=
  List.ofFn (fun j => (A.col j, Pi.single j 1))

theorem coordinateRows_matrixBits {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    coordinateRows (transposeBits n (matrixBits A)) = (columnRows A).map rowBits := by
  rw [transposeBits_matrixBits]
  unfold coordinateRows
  have hl : (matrixBits A.transpose).length = n := by simp [matrixBits]
  rw [hl, identityBits_eq_matrixBits]
  apply List.ext_getElem
  · simp [matrixBits, columnRows]
  · intro j hj hj'
    simp only [matrixBits, columnRows, List.getElem_zip, List.getElem_ofFn,
      List.getElem_map, rowBits]
    congr 1
    congr 1
    funext i
    simp [Pi.single_apply, Matrix.one_apply, eq_comm]

theorem columnRows_represents {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    ∀ r ∈ columnRows A, Represents A.mulVecLin r := by
  intro r hr
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
  exact Matrix.mulVec_single_one A j

theorem rowSpan_columnRows {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    rowSpan (columnRows A) = A.mulVecLin.range := by
  rw [Matrix.range_mulVecLin]
  unfold rowSpan
  congr 1
  ext v
  simp only [Set.mem_setOf_eq, columnRows, List.mem_ofFn, Set.mem_range]
  constructor
  · rintro ⟨r, ⟨j, rfl⟩, hr⟩
    exact ⟨j, hr⟩
  · rintro ⟨j, hj⟩
    exact ⟨(A.col j, Pi.single j 1), ⟨j, rfl⟩, hj⟩

/-- The output width is unary; matrix rows and the right-hand side are raw bits. -/
noncomputable def matrixSolveProg : PolyTimeFun (Unary × List BitStr × BitStr) BitStr :=
  basisSolveProg.comp (fst.pair
    ((coordinateRowsProg.comp (transposeBitsProg.comp (fst.pair (fst.comp snd)))).pair
      (snd.comp snd)))

/-- A globally polynomial-time solver for every consistent binary matrix system. -/
theorem matrixSolveProg_correct {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) (v : Fin m → ZMod 2)
    (hv : ∃ x, A.mulVec x = v) :
    A.mulVec (vectorValue n (matrixSolveProg (unary n, matrixBits A, vectorBits v))) = v := by
  change A.mulVecLin (vectorValue n (basisSolveProg
    (unary n, coordinateRows (transposeBits (unary n).length (matrixBits A)), vectorBits v))) = v
  rw [length_unary, coordinateRows_matrixBits]
  apply basisSolveProg_correct A.mulVecLin _ (columnRows_represents A) v
  rw [rowSpan_columnRows, LinearMap.mem_range]
  exact hv

/-- Coordinatewise addition of binary matrices. -/
noncomputable def addMatrixBitsProg : PolyTimeFun (List BitStr × List BitStr) (List BitStr) :=
  (map BinaryPolynomial.xorBitsProg).comp zip

theorem addMatrixBitsProg_correct {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) (ZMod 2)) :
    addMatrixBitsProg (matrixBits A, matrixBits B) = matrixBits (A + B) := by
  change ((matrixBits A).zip (matrixBits B)).map (fun p => BinaryPolynomial.xorBits p.1 p.2) = _
  apply List.ext_getElem
  · simp [matrixBits]
  · intro i hi hj
    simp only [matrixBits, List.getElem_map, List.getElem_zip, List.getElem_ofFn]
    exact xorBits_vectorBits _ _

end MIPRE.LowDegree.BinaryLinear

end

/- MIPRE.Foundations.LowDegree.BinaryMatrixInverse -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Uniform binary matrix inversion -/

namespace MIPRE.LowDegree.BinaryLinear

open Cost Cost.PolyTimeFun

/-- The coefficient vector selected by the deterministic elimination algorithm. -/
def matrixSolution {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (v : Fin m → ZMod 2) : Fin n → ZMod 2 :=
  (typedReduce (typedBasis (columnRows A)) (v, 0)).2

theorem matrixSolveProg_encoding {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) (v : Fin m → ZMod 2) :
    matrixSolveProg (unary n, matrixBits A, vectorBits v) = vectorBits (matrixSolution A v) := by
  change basisSolveProg
    (unary n, coordinateRows (transposeBits (unary n).length (matrixBits A)), vectorBits v) = _
  rw [length_unary, coordinateRows_matrixBits, basisSolveProg_encoding]
  rfl

theorem matrixSolution_correct {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) (v : Fin m → ZMod 2)
    (hv : ∃ x, A.mulVec x = v) : A.mulVec (matrixSolution A v) = v := by
  have h := matrixSolveProg_correct A v hv
  rwa [matrixSolveProg_encoding, vectorValue_vectorBits] at h

/-- The inverse is assembled column by column, solving for each standard basis vector. -/
def inverseMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) :
    Matrix (Fin n) (Fin n) (ZMod 2) :=
  fun i j => matrixSolution A (Pi.single j 1) i

/-- For nonsingular matrices, the computed columns form a right inverse. -/
theorem mul_inverseMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2))
    (hA : Function.Surjective A.mulVec) : A * inverseMatrix A = 1 := by
  ext i j
  have h := congrFun (matrixSolution_correct A (Pi.single j 1) (hA _)) i
  change (A.mulVec (matrixSolution A (Pi.single j 1))) i = (1 : Matrix (Fin n) (Fin n) (ZMod 2)) i j
  rw [h]
  simp [Pi.single_apply, Matrix.one_apply, eq_comm]

/-- Over the finite binary field the computed right inverse is also a left inverse. -/
theorem inverseMatrix_mul {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2))
    (hA : Function.Surjective A.mulVec) : inverseMatrix A * A = 1 :=
  mul_eq_one_comm.mp (mul_inverseMatrix A hA)

noncomputable def inverseColumnsProg : PolyTimeFun (Unary × List BitStr) (List BitStr) :=
  let solve : PolyTimeFun (BitStr × (Unary × List BitStr)) BitStr :=
    matrixSolveProg.comp ((fst.comp snd).pair ((snd.comp snd).pair fst))
  (mapWith solve).comp ((identityBitsProg.comp fst).pair (PolyTimeFun.id _))

theorem inverseColumnsProg_encoding {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) :
    inverseColumnsProg (unary n, matrixBits A) = matrixBits (inverseMatrix A).transpose := by
  change (identityBits (unary n).length).map
    (fun v => matrixSolveProg (unary n, matrixBits A, v)) = _
  rw [length_unary, identityBits_eq_matrixBits]
  simp only [matrixBits, List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  have hj : (1 : Matrix (Fin n) (Fin n) (ZMod 2)) j = Pi.single j 1 := by
    funext i
    simp [Pi.single_apply, Matrix.one_apply, eq_comm]
  change matrixSolveProg (unary n, matrixBits A, vectorBits ((1 : Matrix (Fin n) (Fin n) (ZMod 2)) j)) = _
  rw [hj, matrixSolveProg_encoding]
  rfl

/-- One globally polynomial-time ambient program for binary matrix inversion.
The dimension is explicit and unary; correctness requires a nonsingular matrix. -/
noncomputable def inverseMatrixProg : PolyTimeFun (Unary × List BitStr) (List BitStr) :=
  transposeBitsProg.comp (fst.pair inverseColumnsProg)

/-- The raw program prints canonical coordinates of the constructed inverse matrix. -/
theorem inverseMatrixProg_encoding {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) :
    inverseMatrixProg (unary n, matrixBits A) = matrixBits (inverseMatrix A) := by
  change transposeBits (unary n).length (inverseColumnsProg (unary n, matrixBits A)) = _
  rw [length_unary, inverseColumnsProg_encoding, transposeBits_matrixBits, Matrix.transpose_transpose]

/-- The printed matrix passes both executable multiplication checks. -/
theorem inverseMatrixProg_correct {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2))
    (hA : Function.Surjective A.mulVec) :
    mulBits n (matrixBits A) (inverseMatrixProg (unary n, matrixBits A)) = identityBits n ∧
    mulBits n (inverseMatrixProg (unary n, matrixBits A)) (matrixBits A) = identityBits n := by
  rw [inverseMatrixProg_encoding, mulBits_matrixBits, mulBits_matrixBits,
    mul_inverseMatrix A hA, inverseMatrix_mul A hA, identityBits_eq_matrixBits]
  exact ⟨rfl, rfl⟩

end MIPRE.LowDegree.BinaryLinear

end

/- MIPRE.Foundations.LowDegree.BinaryCirculant -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/





section

/-! # Binary cyclic group algebras as circulant matrices -/

noncomputable section

namespace MIPRE.LowDegree.BinaryLinear

open Cost

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The regular representation of a finite binary group algebra is circulant. -/
def groupMatrix (z : AddMonoidAlgebra (ZMod 2) G) : Matrix G G (ZMod 2) :=
  Matrix.circulant z.coeff

theorem groupMatrix_mul (z w : AddMonoidAlgebra (ZMod 2) G) :
    groupMatrix (z * w) = groupMatrix z * groupMatrix w := by
  rw [groupMatrix, groupMatrix, groupMatrix, Matrix.circulant_mul]
  congr 1
  funext g
  rw [AddMonoidAlgebra.coeff_mul_apply_right]
  rw [Finsupp.sum_fintype _ _ (by intro j; simp)]
  simp only [Matrix.mulVec, dotProduct, Matrix.circulant_apply, sub_eq_add_neg]

/-- The identity and product laws allow algebraic square roots to be used as matrices. -/
def groupMatrixHom : AddMonoidAlgebra (ZMod 2) G →+* Matrix G G (ZMod 2) where
  toFun := groupMatrix
  map_one' := by
    ext i j
    change (AddMonoidAlgebra.single (0 : G) (1 : ZMod 2)).coeff (i - j) =
      (1 : Matrix G G (ZMod 2)) i j
    simp [Matrix.one_apply, Finsupp.single_apply, sub_eq_zero, eq_comm]
  map_mul' := groupMatrix_mul
  map_zero' := by simp [groupMatrix]
  map_add' := fun z w => by
    ext i j
    simp [groupMatrix]

theorem groupMatrix_injective : Function.Injective (groupMatrix (G := G)) := by
  intro z w h
  apply AddMonoidAlgebra.coeff_injective
  ext g
  simpa [groupMatrix] using congrArg (fun A => A g 0) h

/-- The explicit group-algebra square root gives an exact matrix square root. -/
theorem groupMatrix_binarySquareRoot (hG : Odd (Fintype.card G))
    (z : AddMonoidAlgebra (ZMod 2) G) :
    groupMatrix (binarySquareRoot z) * groupMatrix (binarySquareRoot z) = groupMatrix z := by
  rw [← groupMatrix_mul, binarySquareRoot_mul_self hG]

/-- Coefficient vectors are encoded with the same ordering as binary matrices. -/
def finGroupOfVector {k : ℕ} [NeZero k] (v : Fin k → ZMod 2) :
    AddMonoidAlgebra (ZMod 2) (Fin k) :=
  .ofCoeff (Finsupp.onFinset Finset.univ v (fun i _ => Finset.mem_univ i))

@[simp] theorem coeff_finGroupOfVector {k : ℕ} [NeZero k]
    (v : Fin k → ZMod 2) (i : Fin k) : (finGroupOfVector v).coeff i = v i := by
  simp [finGroupOfVector]

/-- The computed inverse of a nonsingular circulant is again circulant. -/
theorem inverseMatrix_groupMatrix {k : ℕ} [NeZero k]
    (z : AddMonoidAlgebra (ZMod 2) (Fin k))
    (hz : Function.Surjective (groupMatrix z).mulVec) :
    ∃ u : AddMonoidAlgebra (ZMod 2) (Fin k), z * u = 1 ∧
      inverseMatrix (groupMatrix z) = groupMatrix u := by
  haveI : Finite (AddMonoidAlgebra (ZMod 2) (Fin k)) :=
    Finite.of_injective AddMonoidAlgebra.coeff AddMonoidAlgebra.coeff_injective
  have hinj : Function.Injective (fun u => z * u) := by
    intro x y h
    apply groupMatrix_injective
    have hh := congrArg groupMatrix h
    rw [groupMatrix_mul, groupMatrix_mul] at hh
    have hh' := congrArg (fun A => inverseMatrix (groupMatrix z) * A) hh
    simpa only [← Matrix.mul_assoc, inverseMatrix_mul _ hz, Matrix.one_mul] using hh'
  obtain ⟨u, hu⟩ := (Finite.injective_iff_surjective.mp hinj) 1
  change z * u = 1 at hu
  refine ⟨u, hu, ?_⟩
  have hm : groupMatrix z * groupMatrix u = 1 := by
    rw [← groupMatrix_mul, hu]
    exact groupMatrixHom.map_one
  calc
    inverseMatrix (groupMatrix z) = inverseMatrix (groupMatrix z) *
        (groupMatrix z * groupMatrix u) := by rw [hm, Matrix.mul_one]
    _ = groupMatrix u := by rw [← Matrix.mul_assoc, inverseMatrix_mul _ hz, Matrix.one_mul]

/-- The inverse circulant's square root is read from doubled indices of its first column. -/
def inverseRootMatrix {k : ℕ} [NeZero k] (A : Matrix (Fin k) (Fin k) (ZMod 2)) :
    Matrix (Fin k) (Fin k) (ZMod 2) :=
  Matrix.circulant (fun i => inverseMatrix A (i + i) 0)

theorem inverseRootMatrix_square {k : ℕ} [NeZero k] (hk : Odd k)
    (z : AddMonoidAlgebra (ZMod 2) (Fin k))
    (hz : Function.Surjective (groupMatrix z).mulVec) :
    inverseRootMatrix (groupMatrix z) * inverseRootMatrix (groupMatrix z) =
      inverseMatrix (groupMatrix z) := by
  obtain ⟨u, _, hu⟩ := inverseMatrix_groupMatrix z hz
  have hr : inverseRootMatrix (groupMatrix z) = groupMatrix (binarySquareRoot u) := by
    unfold inverseRootMatrix
    rw [hu]
    ext i j
    simp [groupMatrix]
  rw [hr, hu]
  exact groupMatrix_binarySquareRoot (by simpa using hk) u

/-- Transposition preserves the unique inverse of a symmetric matrix. -/
theorem inverseMatrix_isSymm {k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod 2))
    (hA : Function.Surjective A.mulVec) (hs : A.IsSymm) : (inverseMatrix A).IsSymm := by
  have hleft : (inverseMatrix A).transpose * A = 1 := by
    have h := congrArg Matrix.transpose (mul_inverseMatrix A hA)
    simpa only [Matrix.transpose_mul, hs.eq, Matrix.transpose_one] using h
  change (inverseMatrix A).transpose = inverseMatrix A
  calc
    (inverseMatrix A).transpose = (inverseMatrix A).transpose * (A * inverseMatrix A) := by
      rw [mul_inverseMatrix A hA, Matrix.mul_one]
    _ = inverseMatrix A := by rw [← Matrix.mul_assoc, hleft, Matrix.one_mul]

theorem inverseRootMatrix_isSymm {k : ℕ} [NeZero k]
    (z : AddMonoidAlgebra (ZMod 2) (Fin k))
    (hz : Function.Surjective (groupMatrix z).mulVec) (hs : (groupMatrix z).IsSymm) :
    (inverseRootMatrix (groupMatrix z)).IsSymm := by
  obtain ⟨u, _, hu⟩ := inverseMatrix_groupMatrix z hz
  have hi := inverseMatrix_isSymm (groupMatrix z) hz hs
  rw [hu] at hi
  have hc := Matrix.circulant_isSymm_iff.mp hi
  unfold inverseRootMatrix
  rw [hu]
  apply Matrix.circulant_isSymm_iff.mpr
  intro i
  simpa [groupMatrix, neg_add_rev] using hc (i + i)

/-- The explicit doubled-index square root self-dualizes every nonsingular symmetric circulant. -/
theorem inverseRootMatrix_gram {k : ℕ} [NeZero k] (hk : Odd k)
    (z : AddMonoidAlgebra (ZMod 2) (Fin k))
    (hz : Function.Surjective (groupMatrix z).mulVec) (hs : (groupMatrix z).IsSymm) :
    (inverseRootMatrix (groupMatrix z)).transpose * groupMatrix z *
      inverseRootMatrix (groupMatrix z) = 1 := by
  rw [(inverseRootMatrix_isSymm z hz hs).eq]
  have hc : inverseRootMatrix (groupMatrix z) * groupMatrix z =
      groupMatrix z * inverseRootMatrix (groupMatrix z) :=
    Matrix.circulant_mul_comm _ _
  rw [hc, Matrix.mul_assoc, inverseRootMatrix_square hk z hz, mul_inverseMatrix _ hz]

end MIPRE.LowDegree.BinaryLinear

end

end

/- MIPRE.Foundations.LowDegree.BinaryKernel -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Effective generators for a binary matrix kernel -/

namespace MIPRE.LowDegree.BinaryLinear

open Cost Cost.PolyTimeFun

variable {n t : ℕ}

/-- In characteristic two, conditional row addition is a linear map. -/
theorem typedReduceStep_eq_linear (r : Row n t) (p : Pivot n t) :
    typedReduceStep r p = r + (r.1 p.1) • p.2 := by
  rcases binary_eq_zero_or_one (r.1 p.1) with h | h
  · simp [typedReduceStep, h]
  · simp [typedReduceStep, h]
    rfl

def reduceStepLinear (p : Pivot n t) : Row n t →ₗ[ZMod 2] Row n t :=
  LinearMap.id +
    (((LinearMap.proj p.1 : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2).comp
      (LinearMap.fst (ZMod 2) (Fin n → ZMod 2) (Fin t → ZMod 2))).smulRight p.2)

@[simp] theorem reduceStepLinear_apply (p : Pivot n t) (r : Row n t) :
    reduceStepLinear p r = typedReduceStep r p := (typedReduceStep_eq_linear r p).symm

def reduceLinear : List (Pivot n t) → (Row n t →ₗ[ZMod 2] Row n t)
  | [] => LinearMap.id
  | p :: b => (reduceLinear b).comp (reduceStepLinear p)

@[simp] theorem reduceLinear_apply (b : List (Pivot n t)) (r : Row n t) :
    reduceLinear b r = typedReduce b r := by
  induction b generalizing r with
  | nil => rfl
  | cons p b ih =>
    rw [reduceLinear, LinearMap.comp_apply, ih, reduceStepLinear_apply]
    rfl

/-- A row whose value is zero keeps its entire certificate unchanged. -/
theorem typedReduce_zero_value (b : List (Pivot n t)) (x : Fin t → ZMod 2) :
    typedReduce b (0, x) = (0, x) := by
  induction b with
  | nil => rfl
  | cons p b ih =>
    change typedReduce b (typedReduceStep (0, x) p) = _
    have hs : typedReduceStep (0, x) p = (0, x) := by simp [typedReduceStep]
    rw [hs, ih]

/-- Reduce the graph of the original matrix map and retain the certificate.
This is a projection onto its kernel. -/
def kernelMap {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
  (LinearMap.snd (ZMod 2) (Fin m → ZMod 2) (Fin n → ZMod 2)).comp
    ((reduceLinear (typedBasis (columnRows A))).comp (A.mulVecLin.prod LinearMap.id))

theorem kernelMap_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (x : Fin n → ZMod 2) :
    kernelMap A x = (typedReduce (typedBasis (columnRows A)) (A.mulVec x, x)).2 := by
  simp [kernelMap]

/-- Every output of the computed projection is in the matrix kernel. -/
theorem kernelMap_mem_ker {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (x : Fin n → ZMod 2) : kernelMap A x ∈ A.mulVecLin.ker := by
  have hp := typedBasis_represents A.mulVecLin (columnRows A) (columnRows_represents A)
  have hr : Represents A.mulVecLin (A.mulVec x, x) := rfl
  have hrel := represents_typedReduce A.mulVecLin (typedBasis (columnRows A))
    (A.mulVec x, x) hr hp
  have hz := (typedBasis_isPivotBasis (columnRows A)).reduce_eq_zero (A.mulVec x, x) (by
    rw [typedBasis_span, rowSpan_columnRows]
    exact ⟨x, rfl⟩)
  rw [LinearMap.mem_ker, kernelMap_apply]
  exact hrel.trans hz

/-- The projection fixes every vector already in the kernel. -/
theorem kernelMap_fixed {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (x : Fin n → ZMod 2) (hx : x ∈ A.mulVecLin.ker) : kernelMap A x = x := by
  rw [LinearMap.mem_ker] at hx
  rw [kernelMap_apply, show A.mulVec x = 0 from hx, typedReduce_zero_value]

theorem kernelMap_range {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    (kernelMap A).range = A.mulVecLin.ker := by
  apply le_antisymm
  · rintro v ⟨x, rfl⟩
    exact kernelMap_mem_ker A x
  · intro x hx
    exact ⟨x, kernelMap_fixed A x hx⟩

/-- The images of the standard basis generate exactly the matrix kernel. -/
theorem kernel_generators_span {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    Submodule.span (ZMod 2) (Set.range (fun j : Fin n => kernelMap A (Pi.single j 1))) =
      A.mulVecLin.ker := by
  let K := LinearMap.toMatrix' (kernelMap A)
  have hK : K.mulVecLin = kernelMap A := by
    exact Matrix.toLin'_toMatrix' (kernelMap A)
  have hcols : K.col = fun j : Fin n => kernelMap A (Pi.single j 1) := by
    funext j i
    exact LinearMap.toMatrix'_apply (kernelMap A) i j
  rw [← hcols, ← Matrix.range_mulVecLin, hK, kernelMap_range]

/-- Compute at most `n` generators of an `m`-by-`n` binary matrix kernel.
The explicit unary input is the number of columns. -/
noncomputable def kernelGeneratorsProg : PolyTimeFun (Unary × List BitStr) (List BitStr) :=
  let rows := coordinateRowsProg.comp transposeBitsProg
  let basis := basisRowsProg.comp rows
  let reduce := reduceRowsProg.comp (snd.pair fst)
  (map snd).comp ((mapWith reduce).comp (rows.pair basis))

/-- The raw program prints canonical vectors spanning the full matrix kernel. -/
theorem kernelGeneratorsProg_encoding {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    kernelGeneratorsProg (unary n, matrixBits A) =
      List.ofFn (fun j : Fin n => vectorBits (kernelMap A (Pi.single j 1))) := by
  change ((coordinateRows (transposeBits (unary n).length (matrixBits A))).map
    (fun r => reduceRows (basisRowsProg (coordinateRows
      (transposeBits (unary n).length (matrixBits A)))) r)).map Prod.snd = _
  rw [length_unary, coordinateRows_matrixBits, basisRowsProg_correct, List.map_map,
    List.map_map]
  simp only [columnRows, List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  change (reduceRows ((typedBasis (columnRows A)).map pivotBits)
    (rowBits (A.col j, Pi.single j 1))).2 = _
  rw [reduceRows_rowBits]
  change vectorBits (typedReduce (typedBasis (columnRows A)) (A.col j, Pi.single j 1)).2 = _
  rw [kernelMap_apply, Matrix.mulVec_single_one]

/-- The generated family has polynomial length and every vector lies in the kernel. -/
theorem kernelGeneratorsProg_correct {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    (kernelGeneratorsProg (unary n, matrixBits A)).length = n ∧
    (∀ v ∈ kernelGeneratorsProg (unary n, matrixBits A),
      v.length = n ∧ vectorValue n v ∈ A.mulVecLin.ker) ∧
    Submodule.span (ZMod 2)
      {x | ∃ v ∈ kernelGeneratorsProg (unary n, matrixBits A), vectorValue n v = x} =
      A.mulVecLin.ker := by
  rw [kernelGeneratorsProg_encoding]
  refine ⟨List.length_ofFn, ?_, ?_⟩
  · intro v hv
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
    exact ⟨List.length_ofFn, by rw [vectorValue_vectorBits]; exact kernelMap_mem_ker A _⟩
  · convert kernel_generators_span A using 1
    congr 1
    ext x
    simp only [Set.mem_setOf_eq, List.mem_ofFn, Set.mem_range]
    constructor
    · rintro ⟨v, ⟨j, rfl⟩, hj⟩
      exact ⟨j, by simpa using hj⟩
    · rintro ⟨j, hj⟩
      exact ⟨_, ⟨j, rfl⟩, by simpa using hj⟩

end MIPRE.LowDegree.BinaryLinear

end

/- MIPRE.Foundations.LowDegree.BinaryCirculantProg -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/





section

/-! # Executable circulant matrices and their inverse square roots -/

namespace MIPRE.LowDegree.BinaryLinear

open Cost Cost.PolyTimeFun

def rotateLeftBits : BitStr → BitStr
  | [] => []
  | a :: l => l ++ [a]

theorem rotateLeftBits_eq_rotate (l : BitStr) : rotateLeftBits l = l.rotate 1 := by
  cases l <;> simp [rotateLeftBits, List.rotate_eq_rotate', List.rotate']

def rotateRightBits (l : BitStr) : BitStr := (rotateLeftBits l.reverse).reverse

theorem esize_rotateLeftBits (l : BitStr) : esize (rotateLeftBits l) = esize l := by
  cases l with
  | nil => rfl
  | cons a l =>
    have h := esize_list_append l [a]
    simp only [rotateLeftBits, esize_list_cons, esize_list_nil] at *
    omega

theorem esize_rotateRightBits (l : BitStr) : esize (rotateRightBits l) = esize l := by
  rw [rotateRightBits, esize_list_reverse, esize_rotateLeftBits, esize_list_reverse]

noncomputable def rotateLeftBitsProg : PolyTimeFun BitStr BitStr :=
  congr ((casesList (const [])
    (append.comp ((snd.comp snd).pair (cons (fst.comp snd) (const []))))).comp
      ((const ()).pair (PolyTimeFun.id _))) rotateLeftBits (by intro l; cases l <;> rfl)

noncomputable def rotateRightBitsProg : PolyTimeFun BitStr BitStr :=
  reverse.comp (rotateLeftBitsProg.comp reverse)

theorem iterate_rotateRightBits (n : ℕ) (l : BitStr) :
    rotateRightBits^[n] l = (l.reverse.rotate n).reverse := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [rotateRightBits, List.reverse_reverse, rotateLeftBits_eq_rotate, List.rotate_rotate]

theorem rotateRightBitsProg_iterate_size (n : ℕ) (l : BitStr) :
    esize ((rotateRightBitsProg : BitStr → BitStr)^[n] l) ≤ Polynomial.X.eval (esize l) := by
  have hf : (rotateRightBitsProg : BitStr → BitStr) = rotateRightBits := by funext l; rfl
  rw [hf, Polynomial.eval_X]
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [Function.iterate_succ_apply', esize_rotateRightBits]; exact ih

theorem reverse_vectorBits {k : ℕ} (v : Fin k → ZMod 2) :
    (vectorBits v).reverse = vectorBits (fun i => v i.rev) := by
  apply List.ext_getElem
  · simp [vectorBits]
  · intro i hi hj
    simp [vectorBits, List.getElem_reverse, Fin.rev, Nat.sub_sub, Nat.add_comm]

theorem rotate_vectorBits {k : ℕ} [NeZero k] (v : Fin k → ZMod 2) (j : Fin k) :
    (vectorBits v).rotate j = vectorBits (fun i => v (i + j)) := by
  apply List.ext_getElem
  · simp [vectorBits]
  · intro i hi hj
    simp only [List.getElem_rotate, vectorBits, List.length_ofFn, List.getElem_ofFn]
    rfl

/-- Right rotation is translation by the negative column index. -/
theorem iterate_rotateRightBits_vectorBits {k : ℕ} [NeZero k]
    (v : Fin k → ZMod 2) (j : Fin k) :
    rotateRightBits^[j] (vectorBits v) = vectorBits (fun i => v (i - j)) := by
  rw [iterate_rotateRightBits, reverse_vectorBits, rotate_vectorBits, reverse_vectorBits]
  congr 1
  funext i
  rw [Fin.rev_add, Fin.rev_rev]

/-- Print a circulant from its first column. The size and all iteration counts come from the input. -/
noncomputable def circulantBitsProg : PolyTimeFun BitStr (List BitStr) :=
  let columns := (recordIteratesProg rotateRightBitsProg Polynomial.X
    rotateRightBitsProg_iterate_size).comp (length.pair (PolyTimeFun.id _))
  transposeBitsProg.comp (length.pair columns)

theorem circulantBitsProg_correct {k : ℕ} [NeZero k] (v : Fin k → ZMod 2) :
    circulantBitsProg (vectorBits v) = matrixBits (Matrix.circulant v) := by
  have hc : recordIterates rotateRightBits (unary k) (vectorBits v) =
      matrixBits (Matrix.circulant v).transpose := by
    unfold recordIterates matrixBits
    simp only [length_unary]
    apply congrArg List.ofFn
    funext j
    exact iterate_rotateRightBits_vectorBits v j
  change transposeBits (unary (vectorBits v).length).length
    (recordIterates rotateRightBits (unary (vectorBits v).length) (vectorBits v)) = _
  rw [show (vectorBits v).length = k from List.length_ofFn, length_unary, hc,
    transposeBits_matrixBits, Matrix.transpose_transpose]

/-- The coefficient square-root program uses doubled indices also for `Fin k` coordinates. -/
theorem rootBitsProg_vectorBits {k : ℕ} [NeZero k] (hk : Odd k) (v : Fin k → ZMod 2) :
    rootBitsProg (vectorBits v) = vectorBits (fun i => v (i + i)) := by
  rw [rootBitsProg_apply]
  apply List.ext_getElem
  · simp [vectorBits]
  · intro i hi hj
    have hik : i < k := by simpa [vectorBits] using hj
    have h := getD_rootBits (vectorBits v) false (by simpa [vectorBits] using hk)
      (by simpa [vectorBits] using hik)
    change (rootBits (vectorBits v))[i] = _
    have hir : i < (rootBits (vectorBits v)).length := by
      simpa only [rootBitsProg_apply] using hi
    have hleft : (rootBits (vectorBits v)).getD i false = (rootBits (vectorBits v))[i] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hir]
    rw [hleft] at h
    rw [h]
    simp [vectorBits, List.getD_eq_getElem?_getD, Nat.mod_lt _ (NeZero.pos k)]
    rfl

/-- Compute the inverse matrix, read its first column, permute doubled indices,
then print the circulant square root. -/
noncomputable def inverseRootMatrixProg : PolyTimeFun (Unary × List BitStr) (List BitStr) :=
  let firstColumn : PolyTimeFun (List BitStr) BitStr :=
    map ((SAT.ArrayProg.getD false).comp ((const 0).pair (PolyTimeFun.id _)))
  circulantBitsProg.comp (rootBitsProg.comp (firstColumn.comp inverseMatrixProg))

theorem inverseRootMatrixProg_correct {k : ℕ} [NeZero k] (hk : Odd k)
    (A : Matrix (Fin k) (Fin k) (ZMod 2)) :
    inverseRootMatrixProg (unary k, matrixBits A) = matrixBits (inverseRootMatrix A) := by
  change circulantBitsProg (rootBitsProg
    ((inverseMatrixProg (unary k, matrixBits A)).map (fun r => r.getD 0 false))) = _
  rw [inverseMatrixProg_encoding]
  have hc : (matrixBits (inverseMatrix A)).map (fun r => r.getD 0 false) =
      vectorBits (fun i => inverseMatrix A i 0) := by
    simp only [matrixBits, List.map_ofFn, vectorBits]
    apply congrArg List.ofFn
    funext i
    simp [NeZero.pos k]
  rw [hc, rootBitsProg_vectorBits hk, circulantBitsProg_correct]
  rfl

end MIPRE.LowDegree.BinaryLinear

end

/- MIPRE.Foundations.LowDegree.IdempotentSplit -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Deterministic refinement by binary idempotents -/

noncomputable section

namespace MIPRE.LowDegree

variable {R : Type*} [CommRing R] [DecidableEq R]

/-- Split a component by a fixed idempotent and omit its zero children. -/
def splitComponent (e b : R) : List R :=
  [e * b, e * (1 - b)].filter (fun x => decide (x ≠ 0))

theorem mem_splitComponent (e b x : R) :
    x ∈ splitComponent e b ↔ (x = e * b ∨ x = e * (1 - b)) ∧ x ≠ 0 := by
  simp [splitComponent, and_comm]

theorem splitComponent_sum (e b : R) : (splitComponent e b).sum = e := by
  have h : e * b + e * (1 - b) = e := by ring
  by_cases h₁ : e * b = 0 <;> by_cases h₂ : e * (1 - b) = 0 <;>
    simp [splitComponent, h₁, h₂] at h ⊢ <;> exact h

theorem splitComponent_factor {e b x : R} (hx : x ∈ splitComponent e b) :
    ∃ c, x = e * c := by
  rcases (mem_splitComponent e b x).mp hx with ⟨h | h, _⟩
  · exact ⟨b, h⟩
  · exact ⟨1 - b, h⟩

theorem one_sub_idempotent {b : R} (hb : b * b = b) : (1 - b) * (1 - b) = 1 - b := by
  calc
    (1 - b) * (1 - b) = 1 - b - b + b * b := by ring
    _ = 1 - b := by rw [hb]; ring

theorem mul_idempotent {e b : R} (he : e * e = e) (hb : b * b = b) :
    (e * b) * (e * b) = e * b := by
  calc
    (e * b) * (e * b) = (e * e) * (b * b) := by ring
    _ = e * b := by rw [he, hb]

theorem splitComponent_idempotent {e b : R} (he : e * e = e) (hb : b * b = b)
    {x : R} (hx : x ∈ splitComponent e b) : x * x = x := by
  rcases (mem_splitComponent e b x).mp hx with ⟨rfl | rfl, _⟩
  · exact mul_idempotent he hb
  · exact mul_idempotent he (one_sub_idempotent hb)

theorem splitComponent_pairwise (e : R) {b : R} (hb : b * b = b) :
    (splitComponent e b).Pairwise (fun x y => x * y = 0) := by
  apply List.Pairwise.filter
  have hc : (e * b) * (e * (1 - b)) = 0 := by
    calc
      (e * b) * (e * (1 - b)) = (e * e) * (b - b * b) := by ring
      _ = 0 := by rw [hb, sub_self, mul_zero]
  simp [hc]

/-- A finite complete family of nonzero orthogonal idempotents. -/
structure ComponentFamily (l : List R) : Prop where
  nonzero : ∀ e ∈ l, e ≠ 0
  idempotent : ∀ e ∈ l, e * e = e
  orthogonal : l.Pairwise (fun e f => e * f = 0)
  sum_eq_one : l.sum = 1

/-- Refine all current components in the fixed input order. -/
def splitComponents (l : List R) (b : R) : List R := l.flatMap (fun e => splitComponent e b)

theorem ComponentFamily.split {l : List R} (hl : ComponentFamily l) {b : R} (hb : b * b = b) :
    ComponentFamily (splitComponents l b) := by
  constructor
  · intro x hx
    obtain ⟨e, _, hx⟩ := List.mem_flatMap.mp hx
    exact ((mem_splitComponent e b x).mp hx).2
  · intro x hx
    obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hx
    exact splitComponent_idempotent (hl.idempotent e he) hb hx
  · apply List.pairwise_flatMap.mpr
    refine ⟨fun e _ => splitComponent_pairwise e hb, hl.orthogonal.imp ?_⟩
    intro e f hef x hx y hy
    obtain ⟨c, rfl⟩ := splitComponent_factor hx
    obtain ⟨d, rfl⟩ := splitComponent_factor hy
    calc
      (e * c) * (f * d) = (e * f) * (c * d) := by ring
      _ = 0 := by rw [hef, zero_mul]
  · have hs (l : List R) : (splitComponents l b).sum = l.sum := by
      induction l with
      | nil => rfl
      | cons e l ih =>
        simpa only [splitComponents, List.flatMap_cons, List.sum_append,
          splitComponent_sum, List.sum_cons] using congrArg (fun x => e + x) ih
    exact (hs l).trans hl.sum_eq_one

/-- A component is wholly inside or outside a supplied idempotent. -/
def DecidesComponent (e b : R) : Prop := e * b = 0 ∨ e * b = e

theorem splitComponent_decides {e b x : R} (hb : b * b = b) (hx : x ∈ splitComponent e b) :
    DecidesComponent x b := by
  rcases (mem_splitComponent e b x).mp hx with ⟨rfl | rfl, _⟩
  · right
    rw [mul_assoc, hb]
  · left
    calc
      (e * (1 - b)) * b = e * (b - b * b) := by ring
      _ = 0 := by rw [hb, sub_self, mul_zero]

theorem splitComponent_preserves {e b c x : R} (hc : DecidesComponent e c)
    (hx : x ∈ splitComponent e b) : DecidesComponent x c := by
  obtain ⟨d, rfl⟩ := splitComponent_factor hx
  have hm : (e * d) * c = (e * c) * d := by ring
  rcases hc with h | h
  · left
    rw [hm, h, zero_mul]
  · right
    rw [hm, h]

/-- Iterate the deterministic refinement over a fixed generating family. -/
def splitAllComponents (l bs : List R) : List R := bs.foldl splitComponents l

theorem ComponentFamily.splitAll {l bs : List R} (hl : ComponentFamily l)
    (hb : ∀ b ∈ bs, b * b = b) : ComponentFamily (splitAllComponents l bs) := by
  induction bs generalizing l with
  | nil => exact hl
  | cons b bs ih =>
    exact ih (hl.split (hb b (by simp))) (fun c hc => hb c (by simp [hc]))

theorem splitAllComponents_preserves {l bs : List R} {c : R}
    (hc : ∀ e ∈ l, DecidesComponent e c) :
    ∀ e ∈ splitAllComponents l bs, DecidesComponent e c := by
  induction bs generalizing l with
  | nil => exact hc
  | cons b bs ih =>
    apply ih
    intro x hx
    obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hx
    exact splitComponent_preserves (hc e he) hx

theorem splitAllComponents_decides {l bs : List R}
    (hb : ∀ b ∈ bs, b * b = b) :
    ∀ e ∈ splitAllComponents l bs, ∀ b ∈ bs, DecidesComponent e b := by
  induction bs generalizing l with
  | nil => simp
  | cons c bs ih =>
    intro e he b hbmem
    rcases List.mem_cons.mp hbmem with hbc | hbmem
    · subst b
      apply splitAllComponents_preserves (l := splitComponents l c) (bs := bs) ?_ e he
      intro x hx
      obtain ⟨d, _, hx⟩ := List.mem_flatMap.mp hx
      exact splitComponent_decides (hb c (by simp)) hx
    · exact ih (fun b hb' => hb b (by simp [hb'])) e he b hbmem

section BinarySpan

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
variable [Algebra (ZMod 2) R]

/-- Deciding each generator means deciding every binary linear combination. -/
theorem decidesComponent_of_mem_span (e : R) (bs : List R)
    (hb : ∀ b ∈ bs, DecidesComponent e b) (z : R)
    (hz : z ∈ Submodule.span (ZMod 2) {b | b ∈ bs}) : DecidesComponent e z := by
  let L : R →ₗ[ZMod 2] R :=
    { toFun := fun x => e * x
      map_add' := fun x y => mul_add e x y
      map_smul' := fun c x => by simp only [RingHom.id_apply, mul_smul_comm] }
  have hs : Submodule.span (ZMod 2) {b | b ∈ bs} ≤
      (Submodule.span (ZMod 2) ({e} : Set R)).comap L := by
    apply Submodule.span_le.mpr
    intro b hbmem
    change e * b ∈ Submodule.span (ZMod 2) ({e} : Set R)
    rcases hb b hbmem with h | h
    · rw [h]
      exact Submodule.zero_mem _
    · rw [h]
      exact Submodule.subset_span (Set.mem_singleton e)
  have hm : e * z ∈ Submodule.span (ZMod 2) ({e} : Set R) := hs hz
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
  rcases BinaryLinear.binary_eq_zero_or_one c with rfl | rfl
  · left
    simpa only [zero_smul] using hc.symm
  · right
    simpa only [one_smul] using hc.symm

/-- Separating a spanning family of fixed vectors makes every remaining component primitive. -/
theorem splitAllComponents_primitive {l bs : List R} (hl : ComponentFamily l)
    (hb : ∀ b ∈ bs, b * b = b)
    (hspan : ∀ z : R, z * z = z → z ∈ Submodule.span (ZMod 2) {b | b ∈ bs}) :
    ∀ e ∈ splitAllComponents l bs, PrimitiveBinaryComponent e := by
  intro e he
  have hf := hl.splitAll hb
  refine ⟨hf.nonzero e he, hf.idempotent e he, fun z hz => ?_⟩
  exact decidesComponent_of_mem_span e bs (splitAllComponents_decides hb e he) z (hspan z hz)

/-- Nonzero orthogonal idempotents are linearly independent over the binary base field. -/
theorem ComponentFamily.linearIndependent {l : List R} (hl : ComponentFamily l) :
    LinearIndependent (ZMod 2) (fun i : Fin l.length => l.get i) := by
  have ho (i j : Fin l.length) (hij : i ≠ j) : l.get i * l.get j = 0 := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact hl.orthogonal.rel_get_of_lt h
    · rw [mul_comm]
      exact hl.orthogonal.rel_get_of_lt h
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have h := congrArg (fun x : R => x * l.get j) hc
  simp only [Finset.sum_mul, smul_mul_assoc, zero_mul] at h
  have he (i : Fin l.length) : l.get i * l.get j = if i = j then l.get j else 0 := by
    split
    · subst i
      exact hl.idempotent _ (List.get_mem _ _)
    · exact ho i j ‹i ≠ j›
  simp only [he, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  exact (smul_eq_zero.mp h).resolve_right (hl.nonzero _ (List.get_mem _ _))

/-- Thus refinement can retain at most the ambient vector-space dimension. -/
theorem ComponentFamily.length_le_finrank [Module.Finite (ZMod 2) R]
    {l : List R} (hl : ComponentFamily l) : l.length ≤ Module.finrank (ZMod 2) R := by
  simpa using hl.linearIndependent.fintype_card_le_finrank

end BinarySpan

end MIPRE.LowDegree

end

end

/- MIPRE.Foundations.LowDegree.BinaryGroupAlgebra -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Effective binary cyclic group algebra coordinates -/

noncomputable section

namespace MIPRE.LowDegree.BinaryLinear

open Cost Cost.PolyTimeFun

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

instance groupAlgebraCharP (k : ℕ) [NeZero k] :
    CharP (AddMonoidAlgebra (ZMod 2) (Fin k)) 2 :=
  charP_of_injective_algebraMap' (ZMod 2) 2

/-- All cyclic group-algebra coefficients as a binary linear equivalence. -/
def groupCoordinates (k : ℕ) :
    AddMonoidAlgebra (ZMod 2) (Fin k) ≃ₗ[ZMod 2] (Fin k → ZMod 2) :=
  (AddMonoidAlgebra.coeffLinearEquiv (ZMod 2)).trans
    (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) (Fin k))

@[simp] theorem groupCoordinates_apply (k : ℕ)
    (z : AddMonoidAlgebra (ZMod 2) (Fin k)) (i : Fin k) : groupCoordinates k z i = z.coeff i := rfl

@[simp] theorem groupCoordinates_finGroupOfVector {k : ℕ} [NeZero k] (v : Fin k → ZMod 2) :
    groupCoordinates k (finGroupOfVector v) = v := by
  ext i
  simp

@[simp] theorem groupCoordinates_symm_apply {k : ℕ} [NeZero k] (v : Fin k → ZMod 2) :
    (groupCoordinates k).symm v = finGroupOfVector v := by
  apply (groupCoordinates k).injective
  simp

/-- Cyclic convolution, using the verified circulant printer and matrix application. -/
def groupMulBitsProg : PolyTimeFun (BitStr × BitStr) BitStr :=
  applyBitsProg.comp ((circulantBitsProg.comp fst).pair snd)

theorem groupMulBitsProg_correct {k : ℕ} [NeZero k]
    (z w : AddMonoidAlgebra (ZMod 2) (Fin k)) :
    groupMulBitsProg (vectorBits (groupCoordinates k z), vectorBits (groupCoordinates k w)) =
      vectorBits (groupCoordinates k (z * w)) := by
  change applyBits (circulantBitsProg (vectorBits (groupCoordinates k z)))
    (vectorBits (groupCoordinates k w)) = _
  rw [circulantBitsProg_correct, applyBits_matrixBits]
  congr 1
  funext i
  rw [groupCoordinates_apply, AddMonoidAlgebra.coeff_mul_apply_right,
    Finsupp.sum_fintype _ _ (by intro j; simp)]
  simp only [Matrix.mulVec, dotProduct, Matrix.circulant_apply, groupCoordinates_apply,
    sub_eq_add_neg]

/-- Squaring in a binary commutative group algebra is a linear map. -/
def groupSquareLinear (k : ℕ) [NeZero k] :
    AddMonoidAlgebra (ZMod 2) (Fin k) →ₗ[ZMod 2] AddMonoidAlgebra (ZMod 2) (Fin k) :=
  (FiniteField.frobeniusAlgHom (ZMod 2) (AddMonoidAlgebra (ZMod 2) (Fin k))).toLinearMap

@[simp] theorem groupSquareLinear_apply (k : ℕ) [NeZero k]
    (z : AddMonoidAlgebra (ZMod 2) (Fin k)) : groupSquareLinear k z = z * z := by
  simp [groupSquareLinear, FiniteField.frobeniusAlgHom, pow_two]

def groupSquareCoordinates (k : ℕ) [NeZero k] :
    (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) :=
  (groupCoordinates k).toLinearMap.comp
    ((groupSquareLinear k).comp (groupCoordinates k).symm.toLinearMap)

@[simp] theorem groupSquareCoordinates_apply (k : ℕ) [NeZero k]
    (z : AddMonoidAlgebra (ZMod 2) (Fin k)) :
    groupSquareCoordinates k (groupCoordinates k z) = groupCoordinates k (z * z) := by
  simp [groupSquareCoordinates]

def groupSquareMatrix (k : ℕ) [NeZero k] : Matrix (Fin k) (Fin k) (ZMod 2) :=
  LinearMap.toMatrix' (groupSquareCoordinates k)

/-- Print the squaring matrix by applying cyclic convolution to the coordinate units. -/
def groupSquareMatrixProg : PolyTimeFun Unary (List BitStr) :=
  let square := groupMulBitsProg.comp ((PolyTimeFun.id _).pair (PolyTimeFun.id _))
  transposeBitsProg.comp ((PolyTimeFun.id _).pair ((map square).comp identityBitsProg))

theorem groupSquareMatrixProg_correct (k : ℕ) [NeZero k] :
    groupSquareMatrixProg (unary k) = matrixBits (groupSquareMatrix k) := by
  have hc : (identityBits k).map (fun v => groupMulBitsProg (v, v)) =
      matrixBits (groupSquareMatrix k).transpose := by
    rw [identityBits_eq_matrixBits]
    simp only [matrixBits, List.map_ofFn]
    apply congrArg List.ofFn
    funext j
    have hj : (1 : Matrix (Fin k) (Fin k) (ZMod 2)) j = Pi.single j 1 := by
      funext i
      simp [Pi.single_apply, Matrix.one_apply, eq_comm]
    change groupMulBitsProg (vectorBits ((1 : Matrix (Fin k) (Fin k) (ZMod 2)) j),
      vectorBits ((1 : Matrix (Fin k) (Fin k) (ZMod 2)) j)) = _
    rw [hj, ← groupCoordinates_finGroupOfVector (Pi.single j 1), groupMulBitsProg_correct]
    congr 1
    funext i
    change groupCoordinates k (finGroupOfVector (Pi.single j 1) *
      finGroupOfVector (Pi.single j 1)) i = (LinearMap.toMatrix' (groupSquareCoordinates k)) i j
    rw [LinearMap.toMatrix'_apply]
    simp [groupSquareCoordinates]
  change transposeBits (unary k).length ((identityBits (unary k).length).map
    (fun v => groupMulBitsProg (v, v))) = _
  rw [length_unary, hc, transposeBits_matrixBits, Matrix.transpose_transpose]

/-- The fixed-space equation is squaring plus the identity, in characteristic two. -/
def groupFixedMatrix (k : ℕ) [NeZero k] : Matrix (Fin k) (Fin k) (ZMod 2) :=
  groupSquareMatrix k + 1

theorem groupFixedMatrix_ker (k : ℕ) [NeZero k]
    (z : AddMonoidAlgebra (ZMod 2) (Fin k)) :
    groupCoordinates k z ∈ (groupFixedMatrix k).mulVecLin.ker ↔ z * z = z := by
  rw [LinearMap.mem_ker]
  change (groupSquareMatrix k + 1).mulVec (groupCoordinates k z) = 0 ↔ _
  rw [Matrix.add_mulVec, Matrix.one_mulVec]
  have hs : (groupSquareMatrix k).mulVec (groupCoordinates k z) = groupCoordinates k (z * z) := by
    change (LinearMap.toMatrix' (groupSquareCoordinates k)).mulVec _ = _
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix', groupSquareCoordinates_apply]
  rw [hs, ← map_add, ← (groupCoordinates k).map_zero, (groupCoordinates k).injective.eq_iff]
  exact CharTwo.add_eq_zero

/-- Construct the binary fixed-space equation. -/
def groupFixedMatrixProg : PolyTimeFun Unary (List BitStr) :=
  addMatrixBitsProg.comp (groupSquareMatrixProg.pair identityBitsProg)

theorem groupFixedMatrixProg_correct (k : ℕ) [NeZero k] :
    groupFixedMatrixProg (unary k) = matrixBits (groupFixedMatrix k) := by
  change addMatrixBitsProg (groupSquareMatrixProg (unary k), identityBits (unary k).length) = _
  rw [length_unary, groupSquareMatrixProg_correct, identityBits_eq_matrixBits,
    addMatrixBitsProg_correct]
  rfl

/-- At most `k` coefficient vectors generate all idempotents of the binary cyclic algebra. -/
def groupFixedGeneratorsProg : PolyTimeFun Unary (List BitStr) :=
  kernelGeneratorsProg.comp ((PolyTimeFun.id _).pair groupFixedMatrixProg)

def groupFixedGenerator (k : ℕ) [NeZero k] (j : Fin k) :
    AddMonoidAlgebra (ZMod 2) (Fin k) :=
  (groupCoordinates k).symm (kernelMap (groupFixedMatrix k) (Pi.single j 1))

theorem groupFixedGenerator_idempotent (k : ℕ) [NeZero k] (j : Fin k) :
    groupFixedGenerator k j * groupFixedGenerator k j = groupFixedGenerator k j := by
  apply (groupFixedMatrix_ker k _).mp
  rw [groupFixedGenerator, LinearEquiv.apply_symm_apply]
  exact kernelMap_mem_ker _ _

/-- Every idempotent lies in the binary span of the computed generators. -/
theorem groupFixedGenerator_spans (k : ℕ) [NeZero k]
    (z : AddMonoidAlgebra (ZMod 2) (Fin k)) (hz : z * z = z) :
    z ∈ Submodule.span (ZMod 2) (Set.range (groupFixedGenerator k)) := by
  have hc := (groupFixedMatrix_ker k z).mpr hz
  rw [← kernel_generators_span] at hc
  have hm : z ∈ Submodule.map (groupCoordinates k).symm.toLinearMap
      (Submodule.span (ZMod 2) (Set.range (fun j : Fin k =>
        kernelMap (groupFixedMatrix k) (Pi.single j 1)))) :=
    Submodule.mem_map.mpr ⟨groupCoordinates k z, hc, (groupCoordinates k).symm_apply_apply z⟩
  rw [Submodule.map_span, ← Set.range_comp] at hm
  change z ∈ Submodule.span (ZMod 2) (Set.range (groupFixedGenerator k)) at hm
  exact hm

/-- Exact encoding of the computed fixed-space generators; no linear combinations are enumerated. -/
theorem groupFixedGeneratorsProg_correct (k : ℕ) [NeZero k] :
    groupFixedGeneratorsProg (unary k) =
      List.ofFn (fun j => vectorBits (groupCoordinates k (groupFixedGenerator k j))) := by
  change kernelGeneratorsProg (unary k, groupFixedMatrixProg (unary k)) = _
  rw [groupFixedMatrixProg_correct, kernelGeneratorsProg_encoding]
  apply congrArg List.ofFn
  funext j
  rw [groupFixedGenerator, LinearEquiv.apply_symm_apply]

end MIPRE.LowDegree.BinaryLinear

end

end


