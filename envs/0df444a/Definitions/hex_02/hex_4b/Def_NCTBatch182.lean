-- Prove2me | Definitions.hex_02.hex_4b.Def_NCTBatch182
-- name    : NCTBatch182
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:41:35.498367+00:00
-- url     : https://prove2.me/theorems/024bd49b-bb53-5572-a694-51c44ae25a01
-- title:
--   Trace forms and normal coordinates of a finite field
-- statement:
--   The trace Gram matrix and Frobenius action give the linear algebra for constructing a normal element and transporting between bases. The programs implement these coordinate operations for the verifier.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/SAT/NormalElementProg.lean
--   Companion modules in the same revision include MIPRE.Foundations.SAT.TraceGram, MIPRE.Foundations.SAT.FrobeniusMatrix, MIPRE.Foundations.SAT.BasisTransport, MIPRE.Foundations.Introspection.HonestLabelSupport, MIPRE.Foundations.Introspection.HonestHidingStep.

import Definitions.hex_ea.hex_fd.Def_NCTBatch168
import Definitions.hex_9f.hex_d9.Def_NCTBatch107
import Definitions.hex_5e.hex_39.Def_NCTBatch039
import Definitions.hex_34.hex_d3.Def_NCTBatch117
import Definitions.hex_15.hex_2e.Def_NCTBatch080

/- MIPRE.Foundations.SAT.TraceGram -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Effective trace Gram matrices -/

noncomputable section

namespace MIPRE.SAT

open Cost LowDegree LowDegree.BinaryLinear LowDegree.BinaryPolynomial

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

/-- The actual coefficient-vector representation of the unit. -/
theorem shoupBinField_oneBits (k : ℕ) (hk : 1 ≤ k) (v : BitStr) (hv : v.length = k) :
    BinaryPolynomial.oneBits v = (shoupBinField k hk).toBits 1 := by
  apply (shoupRoot_eval_eq_iff k hk _ _ (by simpa using hv)
    ((shoupBinField k hk).length_toBits _)).mp
  rw [shoupRoot_eval_toBits, BinaryPolynomial.evalBits_oneBits]
  intro he
  simp only [he, List.length_nil] at hv
  omega

/-- Output the trace as one base-field bit, rather than an extension-field vector. -/
def shoupTraceBitProg : PolyTimeFun (Unary × BitStr) Bool :=
  ArrayProg.eqBits.comp (shoupTraceProg.pair (BinaryPolynomial.oneBitsProg.comp PolyTimeFun.snd))

theorem shoupTraceBitProg_correct (k : ℕ) (hk : 1 ≤ k)
    (a : (shoupBinField k hk).carrier) :
    shoupTraceBitProg (unary k, (shoupBinField k hk).toBits a) =
      bit (Algebra.trace (ZMod 2) (shoupBinField k hk).carrier a) := by
  change decide (shoupTraceProg (unary k, (shoupBinField k hk).toBits a) =
    BinaryPolynomial.oneBits ((shoupBinField k hk).toBits a)) = _
  rw [shoupTraceProg_correct, shoupBinField_oneBits k hk _ ((shoupBinField k hk).length_toBits a)]
  have hi : Function.Injective (shoupBinField k hk).toBits := by
    intro x y h
    have hh := congrArg (shoupBinField k hk).ofBits h
    simpa only [(shoupBinField k hk).ofBits_toBits] using hh
  unfold bit
  have he : (shoupBinField k hk).toBits
      (algebraMap (ZMod 2) (shoupBinField k hk).carrier
        (Algebra.trace (ZMod 2) (shoupBinField k hk).carrier a)) =
      (shoupBinField k hk).toBits 1 ↔
      Algebra.trace (ZMod 2) (shoupBinField k hk).carrier a = 1 := by
    rw [hi.eq_iff, ← map_one (algebraMap (ZMod 2) (shoupBinField k hk).carrier)]
    exact (algebraMap (ZMod 2) (shoupBinField k hk).carrier).injective.eq_iff
  simp only [he]

/-- The binary trace Gram matrix of any finite field-vector family. -/
def shoupTraceGram (k : ℕ) (hk : 1 ≤ k) {n : ℕ}
    (v : Fin n → (shoupBinField k hk).carrier) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  fun i j => Algebra.trace (ZMod 2) (shoupBinField k hk).carrier (v i * v j)

/-- Construct the full trace Gram matrix of a supplied family. -/
def shoupTraceGramProg : PolyTimeFun (Unary × List BitStr) (List BitStr) :=
  let pairTrace : PolyTimeFun (Unary × BitStr × BitStr) Bool :=
    shoupTraceBitProg.comp (PolyTimeFun.fst.pair shoupMulProg)
  let entry : PolyTimeFun (BitStr × Unary × BitStr) Bool :=
    pairTrace.comp ((PolyTimeFun.fst.comp PolyTimeFun.snd).pair
      ((PolyTimeFun.snd.comp PolyTimeFun.snd).pair PolyTimeFun.fst))
  let row : PolyTimeFun (BitStr × Unary × List BitStr) BitStr :=
    (PolyTimeFun.mapWith entry).comp ((PolyTimeFun.snd.comp PolyTimeFun.snd).pair
      ((PolyTimeFun.fst.comp PolyTimeFun.snd).pair PolyTimeFun.fst))
  (PolyTimeFun.mapWith row).comp
    (PolyTimeFun.snd.pair (PolyTimeFun.fst.pair PolyTimeFun.snd))

/-- Every printed entry is the algebraic trace of the corresponding product. -/
theorem shoupTraceGramProg_correct (k : ℕ) (hk : 1 ≤ k) {n : ℕ}
    (v : Fin n → (shoupBinField k hk).carrier) :
    shoupTraceGramProg (unary k, List.ofFn (fun i => (shoupBinField k hk).toBits (v i))) =
      matrixBits (shoupTraceGram k hk v) := by
  change (List.ofFn (fun i => (shoupBinField k hk).toBits (v i))).map (fun a =>
    (List.ofFn (fun j => (shoupBinField k hk).toBits (v j))).map (fun b =>
      shoupTraceBitProg (unary k, shoupMulProg (unary k, a, b)))) = _
  simp only [List.map_ofFn, matrixBits]
  apply congrArg List.ofFn
  funext i
  simp only [Function.comp_apply, List.map_ofFn, vectorBits]
  apply congrArg List.ofFn
  funext j
  change shoupTraceBitProg (unary k,
    shoupMulProg (unary k, (shoupBinField k hk).toBits (v i),
      (shoupBinField k hk).toBits (v j))) = _
  rw [shoupMulProg_encoding, shoupTraceBitProg_correct]
  rfl

/-- A basis has a nonsingular trace Gram matrix. -/
theorem shoupTraceGram_surjective (k : ℕ) (hk : 1 ≤ k)
    (b : Module.Basis (Fin k) (ZMod 2) (shoupBinField k hk).carrier) :
    Function.Surjective (shoupTraceGram k hk b).mulVec := by
  change Function.Surjective (shoupTraceGram k hk b).mulVecLin
  apply LinearMap.surjective_of_injective
  intro x y h
  apply sub_eq_zero.mp
  have hh : (shoupTraceGram k hk b).mulVecLin (x - y) = 0 := by
    rw [map_sub, show (shoupTraceGram k hk b).mulVecLin x =
      (shoupTraceGram k hk b).mulVecLin y from h, sub_self]
  let z := ∑ j : Fin k, (x - y) j • b j
  have hz : z = 0 := by
    apply (traceForm_nondegenerate (ZMod 2) (shoupBinField k hk).carrier).1 z
    intro w
    have hpair (i : Fin k) :
        Algebra.trace (ZMod 2) (shoupBinField k hk).carrier (b i * z) = 0 := by
      have hc := congrFun hh i
      simpa only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, shoupTraceGram,
        z, Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul, mul_comm,
        Pi.zero_apply] using hc
    rw [Algebra.traceForm_apply, ← b.sum_repr w, Finset.mul_sum, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [mul_smul_comm, map_smul, mul_comm z (b i), hpair, smul_zero]
  funext j
  have hrepr := congrArg (fun a => b.repr a j) hz
  simpa [z, Finsupp.single_apply] using hrepr

/-- Compute the inverse trace Gram matrix of a basis. -/
def shoupInverseGramProg : PolyTimeFun (Unary × List BitStr) (List BitStr) :=
  inverseMatrixProg.comp (PolyTimeFun.fst.pair shoupTraceGramProg)

theorem shoupInverseGramProg_correct (k : ℕ) (hk : 1 ≤ k)
    (b : Module.Basis (Fin k) (ZMod 2) (shoupBinField k hk).carrier) :
    mulBits k (matrixBits (shoupTraceGram k hk b))
        (shoupInverseGramProg (unary k, List.ofFn (fun i => (shoupBinField k hk).toBits (b i)))) =
      identityBits k ∧
    mulBits k (shoupInverseGramProg (unary k, List.ofFn (fun i => (shoupBinField k hk).toBits (b i))))
        (matrixBits (shoupTraceGram k hk b)) = identityBits k := by
  change mulBits k _ (inverseMatrixProg (unary k, shoupTraceGramProg _)) = _ ∧
    mulBits k (inverseMatrixProg (unary k, shoupTraceGramProg _)) _ = _
  rw [shoupTraceGramProg_correct]
  exact inverseMatrixProg_correct _ (shoupTraceGram_surjective k hk b)

end MIPRE.SAT

end

end

/- MIPRE.Foundations.SAT.FrobeniusMatrix -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Computing binary matrices of field maps and of Frobenius -/

noncomputable section

namespace MIPRE.SAT

open Cost LowDegree LowDegree.BinaryLinear LowDegree.BinaryPolynomial

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

/-- Compute a field map on the polynomial basis, then transpose the column list. -/
def fieldMapMatrixProg (f : PolyTimeFun (Unary × BitStr) BitStr) :
    PolyTimeFun Unary (List BitStr) :=
  let columns := (PolyTimeFun.mapWith (f.comp (PolyTimeFun.snd.pair PolyTimeFun.fst))).comp
    (identityBitsProg.pair (PolyTimeFun.id _))
  transposeBitsProg.comp ((PolyTimeFun.id _).pair columns)

/-- A canonically encoded linear map gives its exact matrix in the effective basis. -/
theorem fieldMapMatrixProg_correct (k : ℕ) (hk : 1 ≤ k)
    (L : (shoupBinField k hk).carrier →ₗ[ZMod 2] (shoupBinField k hk).carrier)
    (f : PolyTimeFun (Unary × BitStr) BitStr)
    (hf : ∀ a, f (unary k, (shoupBinField k hk).toBits a) =
      (shoupBinField k hk).toBits (L a)) :
    fieldMapMatrixProg f (unary k) =
      matrixBits (LinearMap.toMatrix (shoupPowerBasis k hk) (shoupPowerBasis k hk) L) := by
  let A := LinearMap.toMatrix (shoupPowerBasis k hk) (shoupPowerBasis k hk) L
  have hc : (identityBits k).map (fun v => f (unary k, v)) = matrixBits A.transpose := by
    apply List.ext_getElem
    · simp [identityBits, matrixBits]
    · intro j hj hj'
      have hjk : j < k := by simpa [identityBits] using hj
      simp only [identityBits, List.getElem_map, List.getElem_range, matrixBits,
        List.getElem_ofFn]
      rw [← shoupPowerBasis_encoding k hk (⟨j, hjk⟩ : Fin k), hf,
        ← shoupCoordinateEquiv_encoding]
      congr 1
      funext i
      exact (LinearMap.toMatrix_apply (shoupPowerBasis k hk) (shoupPowerBasis k hk)
        L i ⟨j, hjk⟩).symm
  change transposeBits (unary k).length
    ((identityBits (unary k).length).map (fun v => f (unary k, v))) = _
  rw [length_unary, hc, transposeBits_matrixBits, Matrix.transpose_transpose]

/-- Frobenius as a binary linear map on the concrete quotient field. -/
def shoupFrobeniusLinear (k : ℕ) (hk : 1 ≤ k) :
    (shoupBinField k hk).carrier →ₗ[ZMod 2] (shoupBinField k hk).carrier :=
  (FiniteField.frobeniusAlgHom (ZMod 2) (shoupBinField k hk).carrier).toLinearMap

@[simp] theorem shoupFrobeniusLinear_apply (k : ℕ) (hk : 1 ≤ k)
    (a : (shoupBinField k hk).carrier) : shoupFrobeniusLinear k hk a = a ^ 2 := by
  simp [shoupFrobeniusLinear, FiniteField.frobeniusAlgHom]

/-- Frobenius in the actual polynomial-basis coordinates. -/
def shoupFrobeniusMatrix (k : ℕ) (hk : 1 ≤ k) : Matrix (Fin k) (Fin k) (ZMod 2) :=
  LinearMap.toMatrix (shoupPowerBasis k hk) (shoupPowerBasis k hk)
    (shoupFrobeniusLinear k hk)

/-- One squaring, including uniform modulus construction. -/
def shoupSquareProg : PolyTimeFun (Unary × BitStr) BitStr :=
  shoupMulProg.comp (PolyTimeFun.fst.pair (PolyTimeFun.snd.pair PolyTimeFun.snd))

theorem shoupSquareProg_correct (k : ℕ) (hk : 1 ≤ k)
    (a : (shoupBinField k hk).carrier) :
    shoupSquareProg (unary k, (shoupBinField k hk).toBits a) =
      (shoupBinField k hk).toBits (shoupFrobeniusLinear k hk a) := by
  change shoupMulProg (unary k, (shoupBinField k hk).toBits a,
    (shoupBinField k hk).toBits a) = _
  rw [shoupMulProg_encoding, shoupFrobeniusLinear_apply, pow_two]

/-- One polynomial-time program constructs the full binary Frobenius matrix. -/
def shoupFrobeniusMatrixProg : PolyTimeFun Unary (List BitStr) :=
  fieldMapMatrixProg shoupSquareProg

theorem shoupFrobeniusMatrixProg_correct (k : ℕ) (hk : 1 ≤ k) :
    shoupFrobeniusMatrixProg (unary k) = matrixBits (shoupFrobeniusMatrix k hk) :=
  fieldMapMatrixProg_correct k hk _ _ (shoupSquareProg_correct k hk)

/-- The full field degree is the degree of Frobenius's minimal polynomial. -/
theorem shoupFrobeniusMatrix_minpoly (k : ℕ) (hk : 1 ≤ k) :
    minpoly (ZMod 2) (shoupFrobeniusMatrix k hk) = Polynomial.X ^ k - 1 := by
  change minpoly (ZMod 2) ((LinearMap.toMatrixAlgEquiv (shoupPowerBasis k hk))
    (shoupFrobeniusLinear k hk)) = _
  rw [minpoly.algEquiv_eq]
  rw [shoupFrobeniusLinear, FiniteField.minpoly_frobeniusAlgHom, shoupBinField_finrank]

/-- The matrix computed by the program has period dividing the field degree. -/
theorem shoupFrobeniusMatrix_period (k : ℕ) (hk : 1 ≤ k) :
    shoupFrobeniusMatrix k hk ^ k = 1 := by
  have h := minpoly.aeval (ZMod 2) (shoupFrobeniusMatrix k hk)
  rw [shoupFrobeniusMatrix_minpoly] at h
  simpa only [map_sub, map_pow, Polynomial.aeval_X, map_one, sub_eq_zero] using h

/-- Odd degree makes the Frobenius minimal polynomial squarefree. -/
theorem shoupFrobeniusMatrix_squarefree (k : ℕ) (hk : 1 ≤ k) (hodd : Odd k) :
    Squarefree (minpoly (ZMod 2) (shoupFrobeniusMatrix k hk)) := by
  rw [shoupFrobeniusMatrix_minpoly]
  have hn : (k : ZMod 2) ≠ 0 := by
    intro hz
    exact hodd.not_two_dvd_nat ((ZMod.natCast_eq_zero_iff k 2).mp hz)
  simpa using (Polynomial.separable_X_pow_sub_C (1 : ZMod 2) hn one_ne_zero).squarefree

/-- On unary degree input the complete matrix construction has polynomial runtime. -/
theorem shoupFrobeniusMatrixProg_time_le : ∃ R : Polynomial ℕ, ∀ k : ℕ,
    ∃ t ≤ R.eval k, shoupFrobeniusMatrixProg.code.Runs (encode (unary k))
      (encode (shoupFrobeniusMatrixProg (unary k))) t := by
  refine ⟨shoupFrobeniusMatrixProg.timeBound.comp (2 * Polynomial.X + 1), fun k => ?_⟩
  obtain ⟨t, ht, hr⟩ := shoupFrobeniusMatrixProg.computes (unary k)
  refine ⟨t, ?_, hr⟩
  simpa [esize_unary] using ht

end MIPRE.SAT

end

end

/- MIPRE.Foundations.SAT.BasisTransport -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Polynomial-time transport to any supplied binary field basis -/

noncomputable section

namespace MIPRE.SAT

open Cost LowDegree LowDegree.BinaryLinear

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

/-- Columns of a new basis in the original, effective polynomial basis. -/
def shoupBasisMatrix (k : ℕ) (hk : 1 ≤ k)
    (b : Module.Basis (Fin k) (ZMod 2) (shoupBinField k hk).carrier) :
    Matrix (Fin k) (Fin k) (ZMod 2) :=
  LinearMap.toMatrix b (shoupPowerBasis k hk) LinearMap.id

/-- The supplied basis vectors are exactly the columns of the change-of-basis matrix. -/
theorem shoupBasisMatrix_encoding (k : ℕ) (hk : 1 ≤ k)
    (b : Module.Basis (Fin k) (ZMod 2) (shoupBinField k hk).carrier) :
    transposeBits k (List.ofFn (fun i => (shoupBinField k hk).toBits (b i))) =
      matrixBits (shoupBasisMatrix k hk b) := by
  have hc : List.ofFn (fun i => (shoupBinField k hk).toBits (b i)) =
      matrixBits (shoupBasisMatrix k hk b).transpose := by
    apply congrArg List.ofFn
    funext j
    rw [← shoupCoordinateEquiv_encoding]
    congr 1
    funext i
    exact (LinearMap.toMatrix_apply b (shoupPowerBasis k hk) LinearMap.id i j).symm
  rw [hc, transposeBits_matrixBits, Matrix.transpose_transpose]

/-- Matrix application sends the new coordinates to the original coordinates. -/
theorem shoupBasisMatrix_mulVec (k : ℕ) (hk : 1 ≤ k)
    (b : Module.Basis (Fin k) (ZMod 2) (shoupBinField k hk).carrier)
    (a : (shoupBinField k hk).carrier) :
    (shoupBasisMatrix k hk b).mulVec (b.equivFun a) = shoupCoordinateEquiv k hk a :=
  LinearMap.toMatrix_mulVec_repr b (shoupPowerBasis k hk) LinearMap.id a

theorem shoupBasisMatrix_surjective (k : ℕ) (hk : 1 ≤ k)
    (b : Module.Basis (Fin k) (ZMod 2) (shoupBinField k hk).carrier) :
    Function.Surjective (shoupBasisMatrix k hk b).mulVec := by
  intro v
  refine ⟨b.equivFun ((shoupCoordinateEquiv k hk).symm v), ?_⟩
  rw [shoupBasisMatrix_mulVec, LinearEquiv.apply_symm_apply]

/-- Read a field element in an arbitrary basis supplied as polynomial-basis vectors. -/
def shoupInBasisProg : PolyTimeFun (Unary × List BitStr × BitStr) BitStr :=
  matrixSolveProg.comp (PolyTimeFun.fst.pair
    ((transposeBitsProg.comp (PolyTimeFun.fst.pair (PolyTimeFun.fst.comp PolyTimeFun.snd))).pair
      (PolyTimeFun.snd.comp PolyTimeFun.snd)))

/-- The computed coordinates are exactly the mathematical basis coordinates. -/
theorem shoupInBasisProg_correct (k : ℕ) (hk : 1 ≤ k)
    (b : Module.Basis (Fin k) (ZMod 2) (shoupBinField k hk).carrier)
    (a : (shoupBinField k hk).carrier) :
    shoupInBasisProg (unary k, List.ofFn (fun i => (shoupBinField k hk).toBits (b i)),
      (shoupBinField k hk).toBits a) = vectorBits (b.equivFun a) := by
  change matrixSolveProg (unary k,
    transposeBits (unary k).length (List.ofFn (fun i => (shoupBinField k hk).toBits (b i))),
    (shoupBinField k hk).toBits a) = _
  rw [length_unary, shoupBasisMatrix_encoding, ← shoupCoordinateEquiv_encoding,
    matrixSolveProg_encoding]
  congr 1
  have hi : Function.Injective (shoupBasisMatrix k hk b).mulVecLin :=
    LinearMap.injective_iff_surjective.mpr (shoupBasisMatrix_surjective k hk b)
  apply hi
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, matrixSolution_correct _ _
    (shoupBasisMatrix_surjective k hk b _), shoupBasisMatrix_mulVec]

/-- All multiplication-table bits, with the two basis indices as the first two list indices. -/
def shoupMultiplicationTableProg : PolyTimeFun (Unary × List BitStr) (List (List BitStr)) :=
  let entry : PolyTimeFun (BitStr × BitStr × Unary × List BitStr) BitStr :=
    let degree := PolyTimeFun.fst.comp (PolyTimeFun.snd.comp PolyTimeFun.snd)
    let basis := PolyTimeFun.snd.comp (PolyTimeFun.snd.comp PolyTimeFun.snd)
    let product := shoupMulProg.comp (degree.pair
      ((PolyTimeFun.fst.comp PolyTimeFun.snd).pair PolyTimeFun.fst))
    shoupInBasisProg.comp (degree.pair (basis.pair product))
  let row : PolyTimeFun (BitStr × Unary × List BitStr) (List BitStr) :=
    (PolyTimeFun.mapWith entry).comp
      ((PolyTimeFun.snd.comp PolyTimeFun.snd).pair (PolyTimeFun.id _))
  (PolyTimeFun.mapWith row).comp (PolyTimeFun.snd.pair (PolyTimeFun.id _))

/-- Table transport is correct for every supplied basis, including a self-dual normal basis. -/
theorem shoupMultiplicationTableProg_correct (k : ℕ) (hk : 1 ≤ k)
    (b : Module.Basis (Fin k) (ZMod 2) (shoupBinField k hk).carrier) :
    shoupMultiplicationTableProg
      (unary k, List.ofFn (fun i => (shoupBinField k hk).toBits (b i))) =
      List.ofFn (fun i => List.ofFn (fun j => vectorBits (b.equivFun (b i * b j)))) := by
  change (List.ofFn (fun i => (shoupBinField k hk).toBits (b i))).map (fun a =>
    (List.ofFn (fun j => (shoupBinField k hk).toBits (b j))).map (fun c =>
      shoupInBasisProg (unary k, List.ofFn (fun i => (shoupBinField k hk).toBits (b i)),
        shoupMulProg (unary k, a, c)))) = _
  simp only [List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  change shoupInBasisProg (unary k, _, shoupMulProg (unary k,
    (shoupBinField k hk).toBits (b i), (shoupBinField k hk).toBits (b j))) = _
  rw [shoupMulProg_encoding, shoupInBasisProg_correct]

/-- A `k`-vector field basis has quadratic encoded size. -/
theorem esize_shoupBasis (k : ℕ) (hk : 1 ≤ k)
    (v : Fin k → (shoupBinField k hk).carrier) :
    esize (List.ofFn (fun i => (shoupBinField k hk).toBits (v i))) ≤ k * (4 * k + 2) + 1 := by
  have hsize (l : List BitStr) (hl : ∀ a ∈ l, a.length = k) :
      esize l ≤ l.length * (4 * k + 2) + 1 := by
    induction l with
    | nil => simp
    | cons a l ih =>
      have ha := esize_bitStr_le a
      rw [hl a (by simp)] at ha
      have ht := ih (fun x hx => hl x (by simp [hx]))
      rw [esize_list_cons, List.length_cons]
      nlinarith
  simpa using hsize (List.ofFn (fun i => (shoupBinField k hk).toBits (v i))) (by
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact (shoupBinField k hk).length_toBits (v i))

/-- Printing all `k³` table bits, including every solve, takes polynomial time in `k`. -/
theorem shoupMultiplicationTableProg_time_le : ∃ R : Polynomial ℕ, ∀ k : ℕ, ∀ hk : 1 ≤ k,
    ∀ b : Module.Basis (Fin k) (ZMod 2) (shoupBinField k hk).carrier,
    ∃ t ≤ R.eval k, shoupMultiplicationTableProg.code.Runs
      (encode (unary k, List.ofFn (fun i => (shoupBinField k hk).toBits (b i))))
      (encode (shoupMultiplicationTableProg
        (unary k, List.ofFn (fun i => (shoupBinField k hk).toBits (b i))))) t := by
  refine ⟨shoupMultiplicationTableProg.timeBound.comp
    (4 * Polynomial.X ^ 2 + 4 * Polynomial.X + 3), fun k hk b => ?_⟩
  obtain ⟨t, ht, hr⟩ := shoupMultiplicationTableProg.computes
    (unary k, List.ofFn (fun i => (shoupBinField k hk).toBits (b i)))
  refine ⟨t, ht.trans ?_, hr⟩
  have hs : esize (unary k, List.ofFn (fun i => (shoupBinField k hk).toBits (b i))) ≤
      4 * k ^ 2 + 4 * k + 3 := by
    rw [esize_prod, esize_unary]
    have h := esize_shoupBasis k hk b
    nlinarith
  simpa using polynomial_eval_mono shoupMultiplicationTableProg.timeBound hs

end MIPRE.SAT

end

end

/- MIPRE.Foundations.Introspection.HonestLabelSupport -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Support of the actual honest Read and Hide answers

A nonzero entry of either adaptive measurement forces every reported vector
to lie in the active coordinate register. The statements cover the full answer
alphabet: no support or honest-format assumption is imposed on the answer.
-/

noncomputable section

namespace MIPRE.Introspection.Honest

open Finset Matrix Classical Weyl
open scoped Kronecker
set_option linter.unusedSectionVars false

variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι]

theorem support_mono {S V : Finset ι} (h : S ⊆ V) {x : ι → F}
    (hx : CL.proj S x = x) : CL.proj V x = x := by
  calc
    CL.proj V x = CL.proj V (CL.proj S x) := congrArg (CL.proj V) hx.symm
    _ = CL.proj S x := CL.proj_proj_of_subset' h x
    _ = x := hx

theorem proj_coordinateInsert_of_subset {S V : Finset ι} (h : S ⊆ V)
    (x : Fin (Fintype.card S) → F) : CL.proj V (coordinateInsert S x) = coordinateInsert S x := by
  funext i
  by_cases hi : i ∈ S
  · simp [CL.proj_apply, coordinateInsert, hi, h hi]
  · simp [CL.proj_apply, coordinateInsert, hi]

/-- All three stopping-Hide vectors are supported on the active register. -/
theorem stopHideAnswer_supported {ℓ : ℕ} (P : CL.CLFun F ι ℓ)
    (V : Finset ι) (h : P.SupportedOn V) (x : V → F) :
    CL.proj V (stopHideAnswer P V x).1 = (stopHideAnswer P V x).1 ∧
    CL.proj V (stopHideAnswer P V x).2.1 = (stopHideAnswer P V x).2.1 ∧
    CL.proj V (stopHideAnswer P V x).2.2 = (stopHideAnswer P V x).2.2 := by
  have hS : P.factorOfPrefix 0 0 ⊆ V := by
    cases P with
    | zero => simp [CL.CLFun.factorOfPrefix]
    | cons S L next => exact h.1
  refine ⟨by simp [stopHideAnswer, firstHideAnswer], ?_, ?_⟩
  · exact support_mono hS (dualReadout_first_supported P (insertRegister V x))
  · change CL.proj V (CL.proj (P.factorOfPrefix 0 0)ᶜ (insertRegister V x)) =
      CL.proj (P.factorOfPrefix 0 0)ᶜ (insertRegister V x)
    funext i
    by_cases hi : i ∈ V <;> simp [CL.proj_apply, insertRegister, hi]

/-- A nonzero stopping-Hide entry has no reported coordinates outside its register. -/
theorem stopHide_entry_supported {ℓ : ℕ} (P : CL.CLFun F ι ℓ)
    (V : Finset ι) (h : P.SupportedOn V) (a : HideLabel F ι) (x x' : V → F)
    (ha : stopHide P V a x x' ≠ 0) :
    CL.proj V a.1 = a.1 ∧ CL.proj V a.2.1 = a.2.1 ∧ CL.proj V a.2.2 = a.2.2 := by
  simp only [stopHide, synOf, Matrix.sum_apply] at ha
  obtain ⟨z, hz, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  rw [← (Finset.mem_filter.mp hz).2]
  exact stopHideAnswer_supported P V h z

/-- Both labels of every nonzero Read entry are supported in the active register. -/
theorem readRegister_entry_supported {ℓ : ℕ} (P : CL.CLFun F ι ℓ)
    (V : Finset ι) (h : P.SupportedOn V) (a : ReadLabel F ι) (x x' : V → F)
    (ha : readRegister P V h a x x' ≠ 0) :
    CL.proj V a.1 = a.1 ∧ CL.proj V a.2 = a.2 := by
  induction P generalizing V a with
  | zero =>
      have hz : a = (0, 0) := by
        by_contra hn
        exact ha (by simp [readRegister, hn])
      simp [hz]
  | cons S L next ih =>
      simp only [readRegister, registerOp_apply, Matrix.sum_apply] at ha
      obtain ⟨q, hq, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
      have hj := (Finset.mem_filter.mp hq).2
      change localRead L q.1 (coordinateSplit S V h.1 x).1
          (coordinateSplit S V h.1 x').1 *
        readRegister (next (coordinateInsert S q.1.1)) (V \ S) (h.2 _)
          q.2 (coordinateSplit S V h.1 x).2 (coordinateSplit S V h.1 x').2 ≠ 0 at hterm
      have hr := ih (coordinateInsert S q.1.1) (V \ S) (h.2 _) q.2
        (coordinateSplit S V h.1 x).2 (coordinateSplit S V h.1 x').2
        (mul_ne_zero_iff.mp hterm).2
      rw [← hj]
      constructor
      · change CL.proj V (coordinateInsert S q.1.1 + q.2.1) = _
        rw [map_add, proj_coordinateInsert_of_subset h.1, support_mono sdiff_subset hr.1]
        rfl
      · change CL.proj V (coordinateInsert S q.1.2 + q.2.2) = _
        rw [map_add, proj_coordinateInsert_of_subset h.1, support_mono sdiff_subset hr.2]
        rfl

/-- Every component of a nonzero Hide entry is supported in the active register. -/
theorem hideRegister_entry_supported {ℓ : ℕ} (P : CL.CLFun F ι ℓ) (k : ℕ)
    (V : Finset ι) (h : P.SupportedOn V) (a : HideLabel F ι) (x x' : V → F)
    (ha : hideRegister P k V h a x x' ≠ 0) :
    CL.proj V a.1 = a.1 ∧ CL.proj V a.2.1 = a.2.1 ∧ CL.proj V a.2.2 = a.2.2 := by
  induction P generalizing V a k with
  | zero =>
      cases k <;> exact stopHide_entry_supported .zero V h a x x' ha
  | cons S L next ih =>
      cases k with
      | zero => exact stopHide_entry_supported _ V h a x x' ha
      | succ k =>
          simp only [hideRegister, registerOp_apply, Matrix.sum_apply] at ha
          obtain ⟨q, hq, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
          have hj := (Finset.mem_filter.mp hq).2
          change localRead L q.1 (coordinateSplit S V h.1 x).1
              (coordinateSplit S V h.1 x').1 *
            hideRegister (next (coordinateInsert S q.1.1)) k (V \ S) (h.2 _)
              q.2 (coordinateSplit S V h.1 x).2 (coordinateSplit S V h.1 x').2 ≠ 0 at hterm
          have hr := ih (coordinateInsert S q.1.1) k (V \ S) (h.2 _) q.2
            (coordinateSplit S V h.1 x).2 (coordinateSplit S V h.1 x').2
            (mul_ne_zero_iff.mp hterm).2
          rw [← hj]
          refine ⟨?_, ?_, support_mono sdiff_subset hr.2.2⟩
          · change CL.proj V (coordinateInsert S q.1.1 + q.2.1) = _
            rw [map_add, proj_coordinateInsert_of_subset h.1, support_mono sdiff_subset hr.1]
            rfl
          · change CL.proj V (coordinateInsert S q.1.2 + q.2.2.1) = _
            rw [map_add, proj_coordinateInsert_of_subset h.1, support_mono sdiff_subset hr.2.1]
            rfl

end MIPRE.Introspection.Honest

end
end

/- MIPRE.Foundations.Introspection.HonestHidingStep -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # The local honest hiding step

This identifies the actual stopping Hide measurement with its local dual-X
measurement and untouched X tail in the coordinate split used by the next
adaptive step.
-/

noncomputable section

namespace MIPRE.Introspection.Honest

open Finset Matrix Classical Weyl
open scoped Kronecker
set_option linter.unusedSectionVars false

section Coarse
variable {I J A B C D : Type*} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D]

def coarseOp (f : A → B) (P : A → Matrix I I ℂ) (b : B) : Matrix I I ℂ :=
  ∑ a ∈ Finset.univ.filter (fun a => f a = b), P a

theorem coarseOp_comp (f : A → B) (g : B → C) (P : A → Matrix I I ℂ) (c : C) :
    coarseOp g (coarseOp f P) c = coarseOp (g ∘ f) P c := by
  simp only [coarseOp, Finset.sum_filter]
  have hs (b : B) : (if g b = c then ∑ a, if f a = b then P a else 0 else 0) =
      ∑ a, if g b = c then (if f a = b then P a else 0) else 0 := by
    by_cases hb : g b = c <;> simp [hb]
  simp_rw [hs]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

theorem coarseOp_first (f : A → C) (P : A → Matrix I I ℂ)
    (Q : B → Matrix J J ℂ) (cb : C × B) :
    coarseOp (fun ab : A × B => (f ab.1, ab.2)) (fun ab => P ab.1 ⊗ₖ Q ab.2) cb =
      coarseOp f P cb.1 ⊗ₖ Q cb.2 := by
  rcases cb with ⟨c, b⟩
  simp only [coarseOp, Finset.sum_filter, Fintype.sum_prod_type, Prod.mk.injEq]
  rw [sum_kronecker_left]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : f a = c <;> simp [ha]

end Coarse

variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] {ℓ : ℕ}

def stopLabel (S V : Finset ι)
    (a : (Fin (Fintype.card S) → F) × (↥(V \ S) → F)) : HideLabel F ι :=
  (0, coordinateInsert S a.1, insertRegister (V \ S) a.2)

theorem stopHideAnswer_split (S V : Finset ι) (h : S ⊆ V) (L : CL.RegLinear F S)
    (next : (ι → F) → CL.CLFun F ι ℓ) (x : V → F) :
    stopHideAnswer (.cons S L next) V x =
      stopLabel S V (CL.lperp (coordinateLinear L) (coordinateSplit S V h x).1,
        (coordinateSplit S V h x).2) := by
  simp only [stopHideAnswer, firstHideAnswer, CLChecks.dualReadout,
    CL.CLFun.factorOfPrefix_cons_zero, restrict_insertRegister S V h,
    tail_insertRegister S V h, stopLabel]

/-- Exact factorization of the stopping Hide measurement, with the actual dual map. -/
theorem stopHide_split (S V : Finset ι) (h : S ⊆ V) (L : CL.RegLinear F S)
    (next : (ι → F) → CL.CLFun F ι ℓ) (a : HideLabel F ι) :
    stopHide (.cons S L next) V a =
      registerOp (coordinateSplit S V h)
        (coarseOp (stopLabel S V)
          (fun bt => synOf wX (CL.lperp (coordinateLinear L)) bt.1 ⊗ₖ proj wX bt.2) a) := by
  let f := fun st : (Fin (Fintype.card S) → F) × (↥(V \ S) → F) =>
    (CL.lperp (coordinateLinear L) st.1, st.2)
  have hf (bt : (Fin (Fintype.card S) → F) × (↥(V \ S) → F)) :
      (synOf wX (CL.lperp (coordinateLinear L)) bt.1 ⊗ₖ proj wX bt.2) =
        coarseOp f (fun st => proj wX st.1 ⊗ₖ proj wX st.2) bt :=
    (coarseOp_first _ _ _ bt).symm
  simp_rw [hf]
  rw [coarseOp_comp]
  ext x y
  simp only [stopHide, synOf, coarseOp, registerOp_apply, Matrix.sum_apply,
    Finset.sum_filter]
  apply Fintype.sum_equiv (coordinateSplit S V h)
  intro z
  rw [stopHideAnswer_split S V h L next z]
  by_cases hz : stopLabel S V
      (CL.lperp (coordinateLinear L) (coordinateSplit S V h z).1,
        (coordinateSplit S V h z).2) = a
  · simp only [hz, if_true, Function.comp_apply, f]
    exact congrArg (fun M => M x y) (pauliX_coordinateSplit S V h z)
  · simp [hz, Function.comp_apply, f]

end MIPRE.Introspection.Honest

end
end

/- MIPRE.Foundations.Introspection.ClockSimulation -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Executable clocked simulation at the original exponential index

The clock is computed at index `n`; the source program receives index `2^n`.
Both transformations are actual programs. The repaired exponent-five bound
preserves the original bounded decider on its legal question and answer cut.
-/

noncomputable section

namespace MIPRE.Introspection.ClockSimulation

open Cost Cost.Prog Cost.PolyTimeFun CL.Detyping CL.Detyping.Program

def indexReader : PolyTimeFun Data ℕ := readNat.comp treeHead

def reindexed (x : Data) : Data := .cons (encode (2 ^ indexReader x)) (treeTail x)

def reindexProg : Prog :=
  .let_ indexReader.code (.let_ toUnaryProg (.let_ expBitsProg
    (.cons (.var 0) (callVar 3 treeTail.code))))

theorem reindexProg_closed : reindexProg.WellScoped 1 :=
  ⟨indexReader.closed, toUnaryProg_wellScoped.mono (by omega) _,
    expBitsProg_wellScoped.mono (by omega) _, by simp [WellScoped],
    callVar_wellScoped (by omega) treeTail.closed⟩

/-- The source-index adapter is total even when the incoming index is malformed. -/
theorem reindexProg_runs (x : Data) : ∃ time, reindexProg.Runs x (reindexed x) time := by
  obtain ⟨ti, _, hi⟩ := indexReader.computes x
  obtain ⟨tu, _, hu⟩ := toUnaryProg_runs (indexReader x)
  obtain ⟨te, _, he⟩ := expBitsProg_runs (indexReader x)
  obtain ⟨td, _, hd⟩ := treeTail.computes x
  exact ⟨_, Eval.let_ hi (Eval.let_ (Eval.append_of_wellScoped hu toUnaryProg_wellScoped _)
    (Eval.let_ (Eval.append_of_wellScoped he expBitsProg_wellScoped _)
      (Eval.cons (Eval.var_of_get (i := 0) (by simp))
        (callVar_eval (i := 3) treeTail.closed (by simp) hd))))⟩

theorem reindexed_cons (n : ℕ) (d : Data) :
    reindexed (.cons (encode n) d) = .cons (encode (2 ^ n)) d := by
  simp only [reindexed, indexReader, comp_apply, treeHead_cons, treeTail_cons, readNat_encode]

def clockStage (k lam : ℕ) : Prog :=
  Prog.routeOneCall ClockProgram.clockRoute (growingClock k lam).prog treePair

theorem clockStage_closed (k lam : ℕ) : (clockStage k lam).WellScoped 1 :=
  Prog.routeOneCall_closed _ (growingClock k lam).closed _

theorem clockStage_runs (k lam : ℕ) (x : Data) :
    ∃ time, (clockStage k lam).Runs x (.cons x (.ofNat (ansBound k lam (indexReader x)))) time := by
  obtain ⟨time, hr⟩ := (growingClock k lam).runs (indexReader x)
  exact Prog.routeOneCall_indirect ClockProgram.clockRoute (growingClock k lam).closed
    treePair x _ x _ time rfl hr

def simulationInput (source : Prog) : PolyTimeFun (Data × Data) Data where
  toFun p := .cons p.1 (.cons (encode source) p.2)
  code := .elim 0 .nil (.cons (.var 0) (.cons (.const (encode source)) (.var 1)))
  closed := by simp [WellScoped]
  timeBound := Polynomial.X + Polynomial.C (esize source + 4)
  computes p := by
    rcases p with ⟨ctx, r⟩
    refine ⟨_, ?_, Eval.elim_cons (i := 0) (a := ctx) (b := r) (by rfl)
      (Eval.cons (Eval.var_of_get (i := 0) (by simp))
        (Eval.cons (Eval.const _ _) (Eval.var_of_get (i := 1) (by simp))))⟩
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, esize_prod, esize_data]
    change _ ≤ ctx.size + r.size + 1 + ((encode source).size + 4)
    omega

def reindexStage (source : Prog) : Prog := callWithContext reindexProg (simulationInput source)

theorem reindexStage_closed (source : Prog) : (reindexStage source).WellScoped 1 :=
  callWithContext_closed reindexProg_closed _

theorem reindexStage_runs (source : Prog) (x : Data) (budget : ℕ) :
    ∃ time, (reindexStage source).Runs (.cons x (.ofNat budget))
      (.cons (.ofNat budget) (.cons (encode source) (reindexed x))) time := by
  obtain ⟨time, hr⟩ := reindexProg_runs x
  exact callWithContext_runs reindexProg_closed (simulationInput source) x (.ofNat budget)
    (reindexed x) time hr

/-- This program computes the growing budget, changes the source index, and simulates. -/
def prog (k lam : ℕ) (U : ClockedUniversalMachine) (source : Prog) : Prog :=
  .let_ (clockStage k lam) (.let_ (reindexStage source) U.univT)

theorem prog_closed (k lam : ℕ) (U : ClockedUniversalMachine) (source : Prog) :
    (prog k lam U source).WellScoped 1 :=
  ⟨clockStage_closed k lam, (reindexStage_closed source).mono (by omega) _,
    U.closed.mono (by omega) _⟩

theorem prog_runs (k lam : ℕ) (U : ClockedUniversalMachine) (source : Prog) (x : Data) :
    ∃ time, (prog k lam U source).Runs x
      (clockedResult source (reindexed x) (ansBound k lam (indexReader x))) time := by
  obtain ⟨tc, hc⟩ := clockStage_runs k lam x
  obtain ⟨tr, hr⟩ := reindexStage_runs source x (ansBound k lam (indexReader x))
  obtain ⟨tu, _, hu⟩ := U.run source (reindexed x) (ansBound k lam (indexReader x))
  exact ⟨_, Eval.let_ hc (Eval.append_of_wellScoped
    (Eval.let_ hr (Eval.append_of_wellScoped hu U.closed _))
      ⟨reindexStage_closed source, U.closed.mono (by omega) _⟩ _)⟩

theorem prog_halts (k lam : ℕ) (U : ClockedUniversalMachine) (source : Prog) (x : Data) :
    Halts (prog k lam U source) x := by
  obtain ⟨time, hr⟩ := prog_runs k lam U source x
  exact ⟨_, time, hr⟩

/-- The resulting ordinary decider rejects timeouts and all nonaccepting results. -/
def decider (k lam : ℕ) (U : ClockedUniversalMachine) (source : Prog) : MIPRE.Decider where
  prog := .let_ (prog k lam U source) ClockProgram.checkResult.code
  closed := ⟨prog_closed k lam U source, ClockProgram.checkResult.closed.mono (by omega) _⟩

theorem decider_runs (k lam : ℕ) (U : ClockedUniversalMachine) (source : Prog) (x : Data) :
    ∃ time, (decider k lam U source).prog.Runs x
      (encode (decide (clockedResult source (reindexed x) (ansBound k lam (indexReader x)) =
        .cons (encode true) (encode true)))) time := by
  obtain ⟨time, hr⟩ := prog_runs k lam U source x
  obtain ⟨tc, _, hc⟩ := ClockProgram.checkResult.computes
    (clockedResult source (reindexed x) (ansBound k lam (indexReader x)))
  exact ⟨_, Eval.let_ hr (Eval.append_of_wellScoped hc ClockProgram.checkResult.closed _)⟩

theorem decider_halts (k lam : ℕ) (U : ClockedUniversalMachine) (source : Prog) (x : Data) :
    Halts (decider k lam U source).prog x := by
  obtain ⟨time, hr⟩ := decider_runs k lam U source x
  exact ⟨_, time, hr⟩

theorem decider_accepts_iff (k lam : ℕ) (U : ClockedUniversalMachine) (source : Prog)
    (n : ℕ) (x y a b : BitStr) :
    (decider k lam U source).Accepts n x y a b ↔
      ∃ time ≤ ansBound k lam n, source.Runs (encode (2 ^ n, x, y, a, b)) (encode true) time := by
  obtain ⟨time, hout⟩ := decider_runs k lam U source (encode (n, x, y, a, b))
  have hi : indexReader (encode (n, x, y, a, b)) = n := readNat_encode n
  have he : reindexed (encode (n, x, y, a, b)) = encode (2 ^ n, x, y, a, b) :=
    reindexed_cons n (encode (x, y, a, b))
  rw [hi, he] at hout
  rw [← ClockProgram.clockedResult_eq_iff]
  constructor
  · rintro ⟨t, hr⟩
    exact of_decide_eq_true (encode_injective (hout.deterministic hr).1)
  · intro h
    exact ⟨time, by simpa only [h, decide_true] using hout⟩

/-- The concrete exponent-five clock preserves the original bounded verifier on
the original legal answer alphabet, without enlarging that alphabet. -/
theorem original_decider_preserved {ℓ lam n : ℕ} (U : ClockedUniversalMachine)
    (V : Verifier ℓ) (hV : V.IsBounded lam) (hn : 1 ≤ n) (x y a b : BitStr)
    (hx : x.length ≤ (2 ^ n) ^ lam) (hy : y.length ≤ (2 ^ n) ^ lam)
    (ha : a.length ≤ (2 ^ n) ^ lam) (hb : b.length ≤ (2 ^ n) ^ lam) :
    (decider 5 lam U V.decider.prog).Accepts n x y a b ↔
      V.decider.Accepts (2 ^ n) x y a b := by
  rw [decider_accepts_iff]
  constructor
  · rintro ⟨time, _, hr⟩; exact ⟨time, hr⟩
  · rintro ⟨time, hr⟩
    obtain ⟨r, t, ht, hout⟩ := original_decider_haltsWithin V hV hn x y a b hx hy ha hb
    exact ⟨time, (hout.deterministic hr).2 ▸ ht, hr⟩

end MIPRE.Introspection.ClockSimulation

end
end

/- MIPRE.Foundations.Introspection.DynamicParser -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Uniform introspection tuple parsing with binary bounds

One fixed program reads its register length and original-answer cutoff in
binary. All format and cutoff specifications are exactly those of the fixed
parser, but no parameter value is embedded as a unary program constant.
-/

noncomputable section

namespace MIPRE.Introspection.DynamicParser

open Cost Cost.PolyTimeFun CL.Detyping.Program
open CL.Detyping.DeciderProgram (lengthNat lengthNat_apply)

def fieldOffset : PolyTimeFun ℕ ℕ := inc.comp (inc.comp (ap₂ natBit (const false) (PolyTimeFun.id ℕ)))

@[simp] theorem fieldOffset_apply (Q : ℕ) : fieldOffset Q = 2 * Q + 2 := by
  simp [fieldOffset, Nat.bit_val]

/-- Candidate pair fields, using the runtime binary register dimension. -/
def pairParts : PolyTimeFun (BitStr × ℕ) (BitStr × BitStr) :=
  let off := fieldOffset.comp snd
  (AnswerParser.payloadProg.comp (ap₂ takeBits fst off)).pair
    (AnswerParser.payloadProg.comp (ap₂ dropBits fst off))

@[simp] theorem pairParts_apply (bs : BitStr) (Q : ℕ) :
    pairParts (bs, Q) = AnswerParser.pairParts Q bs := by
  simp [pairParts, AnswerParser.pairParts]

def tripleParts : PolyTimeFun (BitStr × ℕ) (BitStr × BitStr × BitStr) :=
  (fst.comp pairParts).pair (pairParts.comp
    ((ap₂ dropBits fst (fieldOffset.comp snd)).pair snd))

@[simp] theorem tripleParts_apply (bs : BitStr) (Q : ℕ) :
    tripleParts (bs, Q) = AnswerParser.tripleParts Q bs := by
  simp [tripleParts, AnswerParser.tripleParts, AnswerParser.pairParts]

/-- Introspect/Sample validation, uniformly in the binary bounds `Q` and `R`. -/
def pairCheck : PolyTimeFun (BitStr × ℕ × ℕ) Bool :=
  let q : PolyTimeFun (BitStr × ℕ × ℕ) ℕ := fst.comp snd
  let r := snd.comp snd
  let parts := pairParts.comp (fst.pair q)
  ite (ap₂ treeEq (encoded.comp fst) (encoded.comp (AnswerParser.pairBitsProg.comp parts)))
    (ite (ap₂ SAT.ArrayProg.eqNat (lengthNat.comp (fst.comp parts)) q)
      (ap₂ leNat (lengthNat.comp (snd.comp parts)) r) (const false)) (const false)

theorem pairCheck_apply (bs : BitStr) (Q R : ℕ) :
    pairCheck (bs, Q, R) = decide (AnswerParser.pairValid Q R bs) := by
  simp only [pairCheck, AnswerParser.pairValid, PolyTimeFun.ite_apply, ap₂_apply,
    comp_apply, pair_apply, fst_apply, snd_apply, encoded_apply, treeEq_apply,
    AnswerParser.pairBitsProg_apply, pairParts_apply, lengthNat_apply,
    SAT.ArrayProg.eqNat_apply, leNat_apply, const_apply, encode_injective.eq_iff,
    decide_eq_true_eq]
  rw [AnswerParser.decide_and_if, AnswerParser.decide_and_if]
  rfl

/-- Read or Hide validation, with all numeric parameters supplied in binary. -/
def tripleCheck (exactLast : Bool) : PolyTimeFun (BitStr × ℕ × ℕ) Bool :=
  let q : PolyTimeFun (BitStr × ℕ × ℕ) ℕ := fst.comp snd
  let r := snd.comp snd
  let parts := tripleParts.comp (fst.pair q)
  let finalLength := lengthNat.comp (snd.comp (snd.comp parts))
  let lastCheck := if exactLast then ap₂ SAT.ArrayProg.eqNat finalLength r else ap₂ leNat finalLength r
  ite (ap₂ treeEq (encoded.comp fst) (encoded.comp (AnswerParser.tripleBitsProg.comp parts)))
    (ite (ap₂ SAT.ArrayProg.eqNat (lengthNat.comp (fst.comp parts)) q)
      (ite (ap₂ SAT.ArrayProg.eqNat (lengthNat.comp (fst.comp (snd.comp parts))) q)
        lastCheck (const false)) (const false)) (const false)

theorem tripleCheck_apply (bs : BitStr) (Q R : ℕ) (exactLast : Bool) :
    tripleCheck exactLast (bs, Q, R) = decide (AnswerParser.tripleValid Q R exactLast bs) := by
  cases exactLast <;>
    simp only [tripleCheck, AnswerParser.tripleValid, Bool.false_eq_true, if_false, if_true,
      PolyTimeFun.ite_apply, ap₂_apply, comp_apply, pair_apply, fst_apply, snd_apply,
      encoded_apply, treeEq_apply, AnswerParser.tripleBitsProg_apply, tripleParts_apply,
      lengthNat_apply, SAT.ArrayProg.eqNat_apply, leNat_apply, const_apply,
      encode_injective.eq_iff, decide_eq_true_eq] <;>
    rw [AnswerParser.decide_and_if, AnswerParser.decide_and_if, AnswerParser.decide_and_if]

theorem pairCheck_iff (bs : BitStr) (Q R : ℕ) : pairCheck (bs, Q, R) = true ↔
    ∃ y a, y.length = Q ∧ a.length ≤ R ∧ bs = AnswerParser.pairBits y a := by
  rw [pairCheck_apply, ← AnswerParser.pairCheck_apply]
  exact AnswerParser.pairCheck_iff Q R bs

theorem tripleCheck_iff (bs : BitStr) (Q R : ℕ) (exactLast : Bool) :
    tripleCheck exactLast (bs, Q, R) = true ↔
      ∃ y yp a, y.length = Q ∧ yp.length = Q ∧
        (if exactLast then a.length = R else a.length ≤ R) ∧
        bs = AnswerParser.tripleBits y yp a := by
  rw [tripleCheck_apply, ← AnswerParser.tripleCheck_apply]
  exact AnswerParser.tripleCheck_iff Q R exactLast bs

theorem pairCheck_original_cutoff (bs : BitStr) (Q R : ℕ)
    (h : pairCheck (bs, Q, R) = true) : (pairParts (bs, Q)).2.length ≤ R := by
  rw [pairCheck_apply, decide_eq_true_eq] at h
  simpa only [pairParts_apply] using h.2.2

theorem readCheck_original_cutoff (bs : BitStr) (Q R : ℕ)
    (h : tripleCheck false (bs, Q, R) = true) : (tripleParts (bs, Q)).2.2.length ≤ R := by
  rw [tripleCheck_apply, decide_eq_true_eq] at h
  simpa only [tripleParts_apply, Bool.false_eq_true, if_false] using h.2.2.2

end MIPRE.Introspection.DynamicParser

end

end

/- MIPRE.Foundations.Introspection.TypedPrefixChain -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Propagating reported question prefixes through the actual hiding chain

The adjacent hiding, terminal hiding/Read, and Read/Introspect tests preserve
every earlier question prefix. Coarse-graining these accepted-answer relations
before using consistency loops gives a polynomial chain loss, without an
answer-cardinality factor or an assumption that claimed answers are CL images.
-/

noncomputable section

namespace MIPRE.Introspection.TypedEstimates

open Finset Matrix Classical
set_option linter.unusedSectionVars false

variable {PauliType PauliAnswer F ι κ A H K : Type*}
  [Field F] [Fintype ι] [DecidableEq ι] {ℓ : ℕ}

/-- The reported question prefix, with a shared dummy outcome for answer
constructors that do not fit the specified auxiliary question type. -/
def reportedPrefix (P : CL.CLFun F ι ℓ) (m : ℕ) :
    AuxType ℓ → ParsedAnswer (ι → F) A PauliAnswer → Option (ι → F)
  | .introspect, .pair y _ => some (P.outputPrefix m y)
  | .sample, .pair y _ => some (P.outputPrefix m y)
  | .read, .read y _ _ => some (P.outputPrefix m y)
  | .hide _, .hide y _ _ => some (P.outputPrefix m y)
  | _, _ => none

variable (L : Bool → CL.CLFun F ι ℓ) (X Z : PauliType)
  (projectPauli : PauliAnswer → ι → F)
  (D : (ι → F) → (ι → F) → A → A → Bool)
  (DP : PauliType → PauliType → PauliAnswer → PauliAnswer → Bool)

/-- Every prefix already present at the earlier hiding level agrees on an
accepted adjacent hiding edge, including arbitrary off-image claimed outputs. -/
theorem check_hiding_next_prefix (w : Bool) (hL : (L w).SupportedOn univ)
    (k j : Fin ℓ) (hk : k.val + 1 = j.val) (m : ℕ) (hm : m ≤ k.val)
    {a b : ParsedAnswer (ι → F) A PauliAnswer}
    (h : TypedPredicate.check L X Z projectPauli D DP
      (QuestionType.hide w k) (QuestionType.hide w j) a b = true) :
    reportedPrefix (L w) m (.hide k) a = reportedPrefix (L w) m (.hide j) b := by
  have hf := TypedPredicate.check_formats L X Z projectPauli D DP h
  cases a <;> cases b <;> simp [TypedPredicate.fits] at hf
  rename_i y yp x z zp t
  have hp := (TypedPredicate.check_hiding_next L X Z projectPauli D DP w k j hk h).1
  have he := congrArg ((L w).outputPrefix m) hp
  simp only [CLChecks.outputPrefix_outputPrefix hL _ hm] at he
  exact congrArg some he

/-- The last hiding/Read test preserves every question prefix available at
the last hiding level. -/
theorem check_hiding_read_prefix (w : Bool) (hL : (L w).SupportedOn univ)
    (k : Fin ℓ) (hk : k.val + 1 = ℓ) (m : ℕ) (hm : m ≤ k.val)
    {a b : ParsedAnswer (ι → F) A PauliAnswer}
    (h : TypedPredicate.check L X Z projectPauli D DP
      (QuestionType.hide w k) (QuestionType.read w) a b = true) :
    reportedPrefix (L w) m (.hide k) a = reportedPrefix (L w) m .read b := by
  have hf := TypedPredicate.check_formats L X Z projectPauli D DP h
  cases a <;> cases b <;> simp [TypedPredicate.fits] at hf
  rename_i y yp x z zp b
  have hp := (TypedPredicate.check_hiding_read L X Z projectPauli D DP w k hk h).1
  have he := congrArg ((L w).outputPrefix m) hp
  have hm' : m ≤ ℓ - 1 := by omega
  simp only [CLChecks.outputPrefix_outputPrefix hL _ hm'] at he
  exact congrArg some he

/-- Read and Introspect preserve every question prefix in this orientation. -/
theorem check_read_introspect_prefix (w : Bool) (m : ℕ)
    {a b : ParsedAnswer (ι → F) A PauliAnswer}
    (h : TypedPredicate.check L X Z projectPauli D DP
      (QuestionType.read w) (QuestionType.introspect w) a b = true) :
    reportedPrefix (L w) m .read a = reportedPrefix (L w) m .introspect b := by
  have hf := TypedPredicate.check_formats L X Z projectPauli D DP h
  cases a <;> cases b <;> simp [TypedPredicate.fits] at hf
  rename_i y yp a z b
  have hd := TypedPredicate.check_directed_reversed L X Z projectPauli D DP h
  simp only [TypedPredicate.directed, ↓reduceIte] at hd
  have he : z = y ∧ b = a := @of_decide_eq_true _ (Classical.propDecidable _) hd
  exact congrArg (fun y => some ((L w).outputPrefix m y)) he.1.symm

/-- The actual auxiliary path starting at hiding level `j`, followed by Read
and Introspect. Beyond the endpoint it remains at Introspect. -/
def prefixChainType (j : Fin ℓ) (i : ℕ) : AuxType ℓ :=
  if h : j.val + i < ℓ then .hide ⟨j.val + i, h⟩
  else if j.val + i = ℓ then .read else .introspect

@[simp] theorem prefixChainType_zero (j : Fin ℓ) : prefixChainType j 0 = .hide j := by
  simp [prefixChainType, j.isLt]

@[simp] theorem prefixChainType_end (j : Fin ℓ) :
    prefixChainType j (ℓ - j.val + 1) = .introspect := by
  have he : j.val + (ℓ - j.val + 1) = ℓ + 1 := by omega
  simp [prefixChainType, he]

variable [DecidableEq PauliType]

/-- Every step of this path is an actual edge of the introspection graph. -/
theorem prefixChainType_adj (E : PauliType → PauliType → Bool) (w : Bool)
    (j : Fin ℓ) (i : ℕ) (hi : i < ℓ - j.val + 1) :
    TypeGraph.Adj E X Z (.inr (prefixChainType j i, w))
      (.inr (prefixChainType j (i + 1), w)) := by
  by_cases hs : j.val + (i + 1) < ℓ
  · have hp : j.val + i < ℓ := by omega
    simp only [prefixChainType, dif_pos hs, dif_pos hp]
    exact TypeGraph.adj_hide_next E X Z w _ _ (by simp; omega)
  · by_cases hp : j.val + i < ℓ
    · have he : j.val + (i + 1) = ℓ := by omega
      simp only [prefixChainType, dif_neg hs, dif_pos hp, if_pos he]
      exact TypeGraph.adj_hide_read E X Z w _ (by simp; omega)
    · have he : j.val + i = ℓ := by omega
      have hn : j.val + (i + 1) ≠ ℓ := by omega
      simp only [prefixChainType, dif_neg hs, dif_neg hp, if_pos he, if_neg hn]
      exact TypeGraph.symmetric E X Z _ _ (TypeGraph.adj_introspect_read E X Z w)

/-- Accepted answers on every actual path edge preserve the requested earlier
prefix. There is no additional accepted-answer hypothesis in the final bound. -/
theorem prefixChainType_check (w : Bool) (hL : (L w).SupportedOn univ)
    (j : Fin ℓ) (m : ℕ) (hm : m ≤ j.val) (i : ℕ) (hi : i < ℓ - j.val + 1)
    {a b : ParsedAnswer (ι → F) A PauliAnswer}
    (h : TypedPredicate.check L X Z projectPauli D DP
      (.inr (prefixChainType j i, w)) (.inr (prefixChainType j (i + 1), w)) a b = true) :
    reportedPrefix (L w) m (prefixChainType j i) a =
      reportedPrefix (L w) m (prefixChainType j (i + 1)) b := by
  by_cases hs : j.val + (i + 1) < ℓ
  · have hp : j.val + i < ℓ := by omega
    simp only [prefixChainType, dif_pos hs, dif_pos hp] at h ⊢
    exact check_hiding_next_prefix L X Z projectPauli D DP w hL _ _
      (by simp; omega) m (by simp; omega) h
  · by_cases hp : j.val + i < ℓ
    · have he : j.val + (i + 1) = ℓ := by omega
      simp only [prefixChainType, dif_neg hs, dif_pos hp, if_pos he] at h ⊢
      exact check_hiding_read_prefix L X Z projectPauli D DP w hL _
        (by simp; omega) m (by simp; omega) h
    · have he : j.val + i = ℓ := by omega
      have hn : j.val + (i + 1) ≠ ℓ := by omega
      simp only [prefixChainType, dif_neg hs, dif_neg hp, if_pos he, if_neg hn] at h ⊢
      exact check_read_introspect_prefix L X Z projectPauli D DP w m h

end MIPRE.Introspection.TypedEstimates

end

end

/- MIPRE.Foundations.Introspection.HidingMaps -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Guarded coarse maps for the actual adjacent hiding test

The earlier fine label retains only its preceding prefix, current dual output,
and remaining tail. The next map uses the later prefix as a key. A separate
dummy outcome handles malformed answers and prefix mismatches, so each keyed
map is total on the entire answer alphabet and defines a complete measurement.
-/

noncomputable section

namespace MIPRE.Introspection.TypedEstimates

open Finset Matrix Classical

variable {PauliType PauliAnswer F ι κ A H K : Type*}
  [Field F] [Fintype ι] [DecidableEq ι] {ℓ : ℕ}

/-- The fine outcome retained at hiding level `k+1`. Off-format answers have
their own outcome; unused coordinates of a well-formed answer are discarded. -/
def hidingCoarse (P : CL.CLFun F ι ℓ) (k : ℕ) :
    ParsedAnswer (ι → F) A PauliAnswer → Option ((ι → F) × (ι → F) × (ι → F))
  | .hide y yp x => some (P.outputPrefix k y,
      CL.proj (P.factorOfPrefix k (P.outputPrefix k y)) yp,
      CL.proj (CLChecks.prefixRegister P (k + 1) y)ᶜ x)
  | _ => none

/-- Process a retained fine outcome using the later prefix. On a prefix
mismatch the output is the dummy label, rather than an incomplete family. -/
def hidingNextGuarded (P : CL.CLFun F ι ℓ) (k : ℕ) :
    Option (ι → F) → Option ((ι → F) × (ι → F) × (ι → F)) →
      Option ((ι → F) × (ι → F) × (ι → F))
  | some y, some (p, _, x) =>
      if p = P.outputPrefix k y then
        some (p, CLChecks.dualReadout P (k + 1) y x,
          CL.proj (CLChecks.prefixRegister P (k + 2) y)ᶜ x)
      else none
  | _, _ => none

/-- On matching prefixes, the new keyed map factors through exactly the
previous hiding label; no raw discarded tail coordinates are needed. -/
theorem hidingNextGuarded_factor {P : CL.CLFun F ι ℓ} {T : Finset ι}
    (hP : P.SupportedOn T) (k : ℕ) (y yp x z : ι → F)
    (hmatch : P.outputPrefix k y = P.outputPrefix k z) :
    hidingNextGuarded P k (some z) (hidingCoarse P k (.hide y yp x :
      ParsedAnswer (ι → F) A PauliAnswer)) =
        hidingNextEarlier P k (some z) (.hide y yp x :
          ParsedAnswer (ι → F) A PauliAnswer) := by
  have hreg := CLChecks.prefixRegister_congr hP k hmatch
  simp only [hidingNextGuarded, hidingCoarse, hreg, if_pos hmatch,
    CLChecks.dualReadout_proj_compl_prefix hP, hidingNextEarlier, Option.map_some,
    CLChecks.tail_proj_tail P z x (show k + 1 ≤ k + 2 by omega)]

/-- The actual parsed check implies equality of the guarded coarse outcomes.
No support or in-image hypothesis on the answers is used. -/
theorem hiding_next_accepts_guarded
    [Fintype PauliType] [DecidableEq PauliType] [Fintype PauliAnswer]
    [Fintype F] [DecidableEq F] [Fintype A]
    (L : Bool → CL.CLFun F ι ℓ) (X Z : PauliType)
    (projectPauli : PauliAnswer → ι → F)
    (D : (ι → F) → (ι → F) → A → A → Bool)
    (DP : PauliType → PauliType → PauliAnswer → PauliAnswer → Bool)
    (w : Bool) (k j : Fin ℓ) (hk : k.val + 1 = j.val)
    (hL : (L w).SupportedOn univ)
    {a b : ParsedAnswer (ι → F) A PauliAnswer}
    (h : TypedPredicate.check L X Z projectPauli D DP
      (QuestionType.hide w k) (QuestionType.hide w j) a b = true) :
    hidingNextGuarded (L w) k.val (hidingNextLater (L w) k.val b).1
      (hidingCoarse (L w) k.val a) = (hidingNextLater (L w) k.val b).2 := by
  have hf := TypedPredicate.check_formats L X Z projectPauli D DP h
  cases a with
  | pauli a => simp [TypedPredicate.fits] at hf
  | pair y a => simp [TypedPredicate.fits] at hf
  | read y yp a => simp [TypedPredicate.fits] at hf
  | hide y yp x =>
    cases b with
    | pauli b => simp [TypedPredicate.fits] at hf
    | pair z b => simp [TypedPredicate.fits] at hf
    | read z zp b => simp [TypedPredicate.fits] at hf
    | hide z zp t =>
      have hc := TypedPredicate.check_hiding_next L X Z projectPauli D DP w k j hk h
      have hmatch : (L w).outputPrefix k.val y =
          (L w).outputPrefix k.val ((L w).outputPrefix (k.val + 1) z) := by
        rw [CLChecks.outputPrefix_outputPrefix hL z (by omega)]
        exact hc.1
      change hidingNextGuarded (L w) k.val (some ((L w).outputPrefix (k.val + 1) z))
        (hidingCoarse (L w) k.val _) = _
      rw [hidingNextGuarded_factor hL k.val y yp x _ hmatch]
      exact hiding_next_accepts_conditional L X Z projectPauli D DP w k j hk hL h

end MIPRE.Introspection.TypedEstimates

end

end

/- MIPRE.Foundations.SAT.NormalGram -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # The circulant Gram matrix of a supplied normal basis -/

noncomputable section

namespace MIPRE.SAT

open Cost LowDegree LowDegree.BinaryLinear

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

/-- The cyclic Frobenius action with exactly the degree as its index modulus. -/
def shoupFrobeniusCycle (k : ℕ) (hk : 1 ≤ k) [NeZero k] :
    Multiplicative (Fin k) →* ((shoupBinField k hk).carrier ≃ₐ[ZMod 2]
      (shoupBinField k hk).carrier) where
  toFun i := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2)
    (shoupBinField k hk).carrier ^ (Multiplicative.toAdd i).val
  map_one' := by simp
  map_mul' i j := by
    change _ ^ ((Multiplicative.toAdd i + Multiplicative.toAdd j).val) = _
    rw [Fin.val_add]
    have ho := FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic (ZMod 2)
      (shoupBinField k hk).carrier
    rw [shoupBinField_finrank k hk] at ho
    have hm := pow_mod_orderOf (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2)
      (shoupBinField k hk).carrier) ((Multiplicative.toAdd i).val + (Multiplicative.toAdd j).val)
    rw [ho] at hm
    rw [hm, pow_add]

/-- The finite cyclic action agrees with the Frobenius powers used in normality. -/
theorem shoupFrobeniusCycle_apply (k : ℕ) (hk : 1 ≤ k) [NeZero k]
    (i : Fin k) (a : (shoupBinField k hk).carrier) :
    shoupFrobeniusCycle k hk (Multiplicative.ofAdd i) a = a ^ (2 ^ i.val) := by
  change (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2)
    (shoupBinField k hk).carrier ^ i.val) a = _
  rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]
  simp

/-- A normal basis's Gram matrix is the circulant determined by its first column. -/
theorem shoupTraceGram_normal_circulant (k : ℕ) (hk : 1 ≤ k) [NeZero k]
    (b : Module.Basis (Fin k) (ZMod 2) (shoupBinField k hk).carrier)
    (hb : IsNormalBasis b) :
    shoupTraceGram k hk b = Matrix.circulant (fun i => shoupTraceGram k hk b i 0) := by
  obtain ⟨a, ha⟩ := hb
  have hb' (i : Fin k) : b i = shoupFrobeniusCycle k hk (Multiplicative.ofAdd i) a := by
    rw [ha, shoupFrobeniusCycle_apply]
    simp
  have hdiff (i j : Fin k) :
      (shoupFrobeniusCycle k hk (Multiplicative.ofAdd j))⁻¹ *
        shoupFrobeniusCycle k hk (Multiplicative.ofAdd i) =
      shoupFrobeniusCycle k hk (Multiplicative.ofAdd (i - j)) := by
    rw [← map_inv, ← map_mul]
    congr 1
    change Multiplicative.ofAdd (-j + i) = _
    rw [sub_eq_add_neg, add_comm]
  ext i j
  change Algebra.trace (ZMod 2) (shoupBinField k hk).carrier (b i * b j) =
    Algebra.trace (ZMod 2) (shoupBinField k hk).carrier (b (i - j) * b 0)
  rw [mul_comm (b i) (b j), hb', hb', trace_orbit, hdiff, hb', hb']
  simp only [show Multiplicative.ofAdd (0 : Fin k) = 1 from rfl, map_one,
    AlgEquiv.one_apply, mul_comm]

/-- The normal Gram matrix is a concretely identified group-algebra matrix. -/
def shoupNormalGramElement (k : ℕ) (hk : 1 ≤ k) [NeZero k]
    (b : Module.Basis (Fin k) (ZMod 2) (shoupBinField k hk).carrier) :
    AddMonoidAlgebra (ZMod 2) (Fin k) :=
  finGroupOfVector (fun i => shoupTraceGram k hk b i 0)

theorem shoupNormalGramElement_matrix (k : ℕ) (hk : 1 ≤ k) [NeZero k]
    (b : Module.Basis (Fin k) (ZMod 2) (shoupBinField k hk).carrier)
    (hb : IsNormalBasis b) :
    groupMatrix (shoupNormalGramElement k hk b) = shoupTraceGram k hk b := by
  calc
    groupMatrix (shoupNormalGramElement k hk b) =
        Matrix.circulant (fun i => shoupTraceGram k hk b i 0) := by
      ext i j
      simp [groupMatrix, shoupNormalGramElement]
    _ = shoupTraceGram k hk b := (shoupTraceGram_normal_circulant k hk b hb).symm

/-- The doubled-index inverse square root gives the required Gram identity for any normal basis. -/
theorem shoupNormalGram_selfDualize (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k)
    (b : Module.Basis (Fin k) (ZMod 2) (shoupBinField k hk).carrier)
    (hb : IsNormalBasis b) :
    (inverseRootMatrix (shoupTraceGram k hk b)).transpose * shoupTraceGram k hk b *
      inverseRootMatrix (shoupTraceGram k hk b) = 1 := by
  have he := shoupNormalGramElement_matrix k hk b hb
  have hs : (shoupTraceGram k hk b).IsSymm := by
    ext i j
    simp [shoupTraceGram, mul_comm]
  rw [← he] at hs ⊢
  apply inverseRootMatrix_gram hodd _ _ hs
  rw [he]
  exact shoupTraceGram_surjective k hk b

end MIPRE.SAT

end

end

/- MIPRE.Foundations.SAT.FrobeniusAction -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # The faithful cyclic Frobenius representation -/

noncomputable section

namespace MIPRE.SAT

open Cost LowDegree LowDegree.BinaryLinear

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

/-- A group-algebra coefficient vector acts as the corresponding linearized polynomial. -/
def shoupFrobeniusAction (k : ℕ) (hk : 1 ≤ k) [NeZero k] :
    AddMonoidAlgebra (ZMod 2) (Fin k) →ₐ[ZMod 2]
      Module.End (ZMod 2) (shoupBinField k hk).carrier :=
  AddMonoidAlgebra.lift (ZMod 2) _ _
    ((AlgEquiv.toLinearMapHom (ZMod 2) (shoupBinField k hk).carrier).comp
      (shoupFrobeniusCycle k hk))

theorem shoupFrobeniusAction_eq_sum (k : ℕ) (hk : 1 ≤ k) [NeZero k]
    (z : AddMonoidAlgebra (ZMod 2) (Fin k)) :
    shoupFrobeniusAction k hk z = ∑ i : Fin k, z.coeff i •
      (shoupFrobeniusCycle k hk (Multiplicative.ofAdd i)).toLinearMap := by
  rw [shoupFrobeniusAction, AddMonoidAlgebra.lift_apply,
    Finsupp.sum_fintype _ _ (by intro i; simp)]
  rfl

theorem shoupFrobeniusAction_apply (k : ℕ) (hk : 1 ≤ k) [NeZero k]
    (z : AddMonoidAlgebra (ZMod 2) (Fin k)) (a : (shoupBinField k hk).carrier) :
    shoupFrobeniusAction k hk z a = ∑ i : Fin k, z.coeff i • a ^ (2 ^ i.val) := by
  rw [shoupFrobeniusAction_eq_sum]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, AlgEquiv.toLinearMap_apply,
    shoupFrobeniusCycle_apply]

theorem shoupFrobeniusCycle_injective (k : ℕ) (hk : 1 ≤ k) [NeZero k] :
    Function.Injective (fun i : Fin k => shoupFrobeniusCycle k hk (Multiplicative.ofAdd i)) := by
  intro i j hij
  have he := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod 2)
    (shoupBinField k hk).carrier).injective
      (a₁ := (finCongr (shoupBinField_finrank k hk)).symm i)
      (a₂ := (finCongr (shoupBinField_finrank k hk)).symm j) hij
  exact (finCongr (shoupBinField_finrank k hk)).symm.injective he

/-- Faithfulness follows from independence of the distinct Frobenius automorphisms. -/
theorem shoupFrobeniusAction_injective (k : ℕ) (hk : 1 ≤ k) [NeZero k] :
    Function.Injective (shoupFrobeniusAction k hk) := by
  have hli : LinearIndependent (ZMod 2) (fun i : Fin k =>
      (shoupFrobeniusCycle k hk (Multiplicative.ofAdd i)).toLinearMap) :=
    (linearIndependent_algHom_toLinearMap' (ZMod 2)
      (shoupBinField k hk).carrier (shoupBinField k hk).carrier).comp
      (fun i => (shoupFrobeniusCycle k hk (Multiplicative.ofAdd i)).toAlgHom)
      (AlgEquiv.coe_toAlgHom_injective.comp (shoupFrobeniusCycle_injective k hk))
  apply (injective_iff_map_eq_zero (shoupFrobeniusAction k hk).toLinearMap).mpr
  intro z hz
  change shoupFrobeniusAction k hk z = 0 at hz
  rw [shoupFrobeniusAction_eq_sum] at hz
  have hc := (Fintype.linearIndependent_iff.mp hli) _ hz
  apply AddMonoidAlgebra.coeff_injective
  ext i
  exact hc i

/-- A nonzero cyclic operator has a nonzero image among the polynomial-basis vectors. -/
theorem shoupFrobeniusAction_exists_basis_image (k : ℕ) (hk : 1 ≤ k) [NeZero k]
    (z : AddMonoidAlgebra (ZMod 2) (Fin k)) (hz : z ≠ 0) :
    ∃ j : Fin k, shoupFrobeniusAction k hk z (shoupPowerBasis k hk j) ≠ 0 := by
  by_contra h
  push_neg at h
  have he : shoupFrobeniusAction k hk z = 0 :=
    (shoupPowerBasis k hk).ext (fun j => by simpa using h j)
  exact hz (shoupFrobeniusAction_injective k hk (he.trans (map_zero _).symm))

end MIPRE.SAT

end

end

/- MIPRE.Foundations.SAT.NormalElement -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # A normal element from primitive Frobenius projections -/

noncomputable section

namespace MIPRE.SAT

open Cost LowDegree LowDegree.BinaryLinear

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

/-- Deterministically select the first nonzero element, with zero as the empty default. -/
def firstNonzero {E : Type*} [Zero E] [DecidableEq E] : List E → E
  | [] => 0
  | a :: l => if a = 0 then firstNonzero l else a

theorem firstNonzero_eq_zero_iff {E : Type*} [Zero E] [DecidableEq E] (l : List E) :
    firstNonzero l = 0 ↔ ∀ a ∈ l, a = 0 := by
  induction l with
  | nil => simp [firstNonzero]
  | cons a l ih => by_cases h : a = 0 <;> simp [firstNonzero, h, ih]

theorem firstNonzero_property {E : Type*} [Zero E] [DecidableEq E]
    (P : E → Prop) (hzero : P 0) (l : List E) (hl : ∀ a ∈ l, P a) : P (firstNonzero l) := by
  induction l with
  | nil => exact hzero
  | cons a l ih =>
    unfold firstNonzero
    split
    · exact ih (fun b hb => hl b (by simp [hb]))
    · exact hl a (by simp)

/-- Scan the polynomial basis for the first nonzero image of a cyclic operator. -/
def shoupProjectedVector (k : ℕ) (hk : 1 ≤ k) [NeZero k]
    (e : AddMonoidAlgebra (ZMod 2) (Fin k)) : (shoupBinField k hk).carrier :=
  firstNonzero (List.ofFn (fun j => shoupFrobeniusAction k hk e (shoupPowerBasis k hk j)))

theorem shoupProjectedVector_ne_zero (k : ℕ) (hk : 1 ≤ k) [NeZero k]
    (e : AddMonoidAlgebra (ZMod 2) (Fin k)) (he : e ≠ 0) :
    shoupProjectedVector k hk e ≠ 0 := by
  intro hz
  obtain ⟨j, hj⟩ := shoupFrobeniusAction_exists_basis_image k hk e he
  exact hj ((firstNonzero_eq_zero_iff _).mp hz _ (List.mem_ofFn.mpr ⟨j, rfl⟩))

theorem shoupProjectedVector_supported (k : ℕ) (hk : 1 ≤ k) [NeZero k]
    (e : AddMonoidAlgebra (ZMod 2) (Fin k)) (he : e * e = e) :
    shoupFrobeniusAction k hk e (shoupProjectedVector k hk e) = shoupProjectedVector k hk e := by
  apply firstNonzero_property (fun a => shoupFrobeniusAction k hk e a = a) (map_zero _) _
  intro a ha
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
  change (shoupFrobeniusAction k hk e * shoupFrobeniusAction k hk e) _ = _
  rw [← map_mul, he]

/-- Sum the selected nonzero projected vectors, in the computed component order. -/
def shoupNormalElement (k : ℕ) (hk : 1 ≤ k) [NeZero k] : (shoupBinField k hk).carrier :=
  ∑ i : Fin (groupComponents k).length, shoupProjectedVector k hk ((groupComponents k).get i)

theorem shoupNormalElement_projection (k : ℕ) (hk : 1 ≤ k) [NeZero k]
    (j : Fin (groupComponents k).length) :
    shoupFrobeniusAction k hk ((groupComponents k).get j) (shoupNormalElement k hk) =
      shoupProjectedVector k hk ((groupComponents k).get j) := by
  let l := groupComponents k
  have hl := groupComponents_family k
  have ho (i : Fin l.length) (hij : i ≠ j) : l.get j * l.get i = 0 := by
    rcases lt_or_gt_of_ne hij with h | h
    · rw [mul_comm]
      exact hl.orthogonal.rel_get_of_lt h
    · exact hl.orthogonal.rel_get_of_lt h
  have hx (i : Fin l.length) :
      shoupFrobeniusAction k hk (l.get j) (shoupProjectedVector k hk (l.get i)) =
        if i = j then shoupProjectedVector k hk (l.get j) else 0 := by
    by_cases hij : i = j
    · subst i
      rw [if_pos rfl]
      exact shoupProjectedVector_supported k hk _ (hl.idempotent _ (List.get_mem _ _))
    · rw [if_neg hij, ← shoupProjectedVector_supported k hk (l.get i)
        (hl.idempotent _ (List.get_mem _ _))]
      change (shoupFrobeniusAction k hk (l.get j) * shoupFrobeniusAction k hk (l.get i)) _ = 0
      rw [← map_mul, ho i hij, map_zero, LinearMap.zero_apply]
  change shoupFrobeniusAction k hk (l.get j) (∑ i, shoupProjectedVector k hk (l.get i)) = _
  rw [map_sum]
  simp only [hx, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rfl

/-- Evaluation at the constructed element is a linear map from the cyclic algebra. -/
def shoupNormalOrbitMap (k : ℕ) (hk : 1 ≤ k) [NeZero k] :
    AddMonoidAlgebra (ZMod 2) (Fin k) →ₗ[ZMod 2] (shoupBinField k hk).carrier where
  toFun r := shoupFrobeniusAction k hk r (shoupNormalElement k hk)
  map_add' r s := by simp
  map_smul' c r := by simp

/-- No nonzero cyclic operator kills the sum: each primitive component has its own nonzero image. -/
theorem shoupNormalOrbitMap_injective (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k) :
    Function.Injective (shoupNormalOrbitMap k hk) := by
  haveI : Finite (AddMonoidAlgebra (ZMod 2) (Fin k)) :=
    Finite.of_injective _ (groupCoordinates k).injective
  apply (injective_iff_map_eq_zero (shoupNormalOrbitMap k hk)).mpr
  intro r hr
  have hsq : Function.Bijective (fun x : AddMonoidAlgebra (ZMod 2) (Fin k) => x * x) :=
    mul_self_bijective (ZMod.charP 2) (by simpa using hodd)
  have he (i : Fin (groupComponents k).length) : (groupComponents k).get i * r = 0 := by
    let e := (groupComponents k).get i
    have hem := List.get_mem (groupComponents k) i
    have hep := groupComponents_primitive k e hem
    by_contra hne
    obtain ⟨y, hy⟩ := hep.exists_mul_eq hsq (e * r) hne (by rw [← mul_assoc, hep.2.1])
    have h : shoupFrobeniusAction k hk e (shoupNormalElement k hk) = 0 := by
      calc
        shoupFrobeniusAction k hk e (shoupNormalElement k hk) =
            shoupFrobeniusAction k hk ((e * r) * y) (shoupNormalElement k hk) := by rw [hy]
        _ = shoupFrobeniusAction k hk (e * y)
            (shoupFrobeniusAction k hk r (shoupNormalElement k hk)) := by
          rw [show (e * r) * y = (e * y) * r by ring, map_mul]
          rfl
        _ = 0 := by change shoupFrobeniusAction k hk (e * y) (shoupNormalOrbitMap k hk r) = 0
                    rw [hr, map_zero]
    rw [shoupNormalElement_projection] at h
    exact shoupProjectedVector_ne_zero k hk e hep.1 h
  have hs : (∑ i : Fin (groupComponents k).length, (groupComponents k).get i) = 1 := by
    simpa using (groupComponents_family k).sum_eq_one
  calc
    r = (∑ i : Fin (groupComponents k).length, (groupComponents k).get i) * r := by rw [hs, one_mul]
    _ = 0 := by rw [Finset.sum_mul]; simp only [he, Finset.sum_const_zero]

/-- The orbit of the computed normal element is linearly independent. -/
theorem shoupNormalElement_linearIndependent (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k) :
    LinearIndependent (ZMod 2) (fun i : Fin k => shoupNormalElement k hk ^ (2 ^ i.val)) := by
  have h := (Module.Basis.ofEquivFun (groupCoordinates k)).linearIndependent.map'
    (shoupNormalOrbitMap k hk) (LinearMap.ker_eq_bot.mpr (shoupNormalOrbitMap_injective k hk hodd))
  suffices he : (fun i : Fin k => shoupNormalElement k hk ^ (2 ^ i.val)) =
      (shoupNormalOrbitMap k hk) ∘ (Module.Basis.ofEquivFun (groupCoordinates k)) by
    rw [he]
    exact h
  funext i
  simp only [Function.comp_apply, Module.Basis.coe_ofEquivFun]
  change _ = shoupFrobeniusAction k hk ((groupCoordinates k).symm (Pi.single i 1)) _
  rw [shoupFrobeniusAction_apply]
  simp [groupCoordinates_symm_apply]

/-- The explicitly constructed Frobenius orbit as a basis. -/
def shoupNormalBasis (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k) :
    Module.Basis (Fin k) (ZMod 2) (shoupBinField k hk).carrier :=
  basisOfLinearIndependentOfCardEqFinrank (shoupNormalElement_linearIndependent k hk hodd)
    (by simp [shoupBinField_finrank k hk])

@[simp] theorem shoupNormalBasis_apply (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k)
    (i : Fin k) : shoupNormalBasis k hk hodd i = shoupNormalElement k hk ^ (2 ^ i.val) := by
  rw [shoupNormalBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

theorem shoupNormalBasis_normal (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k) :
    IsNormalBasis (shoupNormalBasis k hk hodd) := by
  refine ⟨shoupNormalElement k hk, fun i => ?_⟩
  simp

end MIPRE.SAT

end

end

/- MIPRE.Foundations.SAT.FrobeniusActionProg -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Uniform programs for Frobenius orbits and cyclic operators -/

noncomputable section

namespace MIPRE.SAT

open Cost Cost.PolyTimeFun LowDegree LowDegree.BinaryLinear Polynomial

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

def shoupSquareStateProg : PolyTimeFun (Unary × BitStr) (Unary × BitStr) :=
  fst.pair shoupSquareProg

theorem shoupSquareProg_length_le (u : Unary) (v : BitStr) :
    (shoupSquareProg (u, v)).length ≤ v.length :=
  BinaryPolynomial.length_mulReduce_le _ _ _

theorem shoupSquareStateProg_iterate_width (n : ℕ) (s : Unary × BitStr) :
    ((shoupSquareStateProg : (Unary × BitStr) → (Unary × BitStr))^[n] s).1 = s.1 ∧
    ((shoupSquareStateProg : (Unary × BitStr) → (Unary × BitStr))^[n] s).2.length ≤ s.2.length := by
  induction n with
  | zero => exact ⟨rfl, le_rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨ih.1, (shoupSquareProg_length_le _ _).trans ih.2⟩

theorem shoupSquareStateProg_iterate_size (n : ℕ) (s : Unary × BitStr) :
    esize ((shoupSquareStateProg : (Unary × BitStr) → (Unary × BitStr))^[n] s) ≤
      (5 * X + 5 : Polynomial ℕ).eval (esize s) := by
  obtain ⟨hu, hv⟩ := shoupSquareStateProg_iterate_width n s
  have hs := esize_bitStr_le
    ((shoupSquareStateProg : (Unary × BitStr) → (Unary × BitStr))^[n] s).2
  have hi := length_le_esize_bitStr s.2
  have hp : esize s = esize s.1 + esize s.2 + 1 := rfl
  rw [esize_prod, hu]
  simp only [eval_add, eval_mul, eval_ofNat, eval_X, esize_prod]
  omega

theorem shoupSquareStateProg_iterate_correct (k : ℕ) (hk : 1 ≤ k)
    (a : (shoupBinField k hk).carrier) (n : ℕ) :
    ((shoupSquareStateProg : (Unary × BitStr) → (Unary × BitStr))^[n]
      (unary k, (shoupBinField k hk).toBits a)) =
    (unary k, (shoupBinField k hk).toBits (a ^ (2 ^ n))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    change (unary k, shoupSquareProg (unary k, (shoupBinField k hk).toBits (a ^ (2 ^ n)))) = _
    rw [shoupSquareProg_correct, shoupFrobeniusLinear_apply, ← pow_mul, ← pow_succ]

/-- Print exactly `k` successive Frobenius powers of an encoded field element. -/
def shoupOrbitProg : PolyTimeFun (Unary × BitStr) (List BitStr) :=
  (map snd).comp ((recordIteratesProg shoupSquareStateProg (5 * X + 5)
    shoupSquareStateProg_iterate_size).comp (fst.pair (PolyTimeFun.id _)))

theorem shoupOrbitProg_correct (k : ℕ) (hk : 1 ≤ k) (a : (shoupBinField k hk).carrier) :
    shoupOrbitProg (unary k, (shoupBinField k hk).toBits a) =
      List.ofFn (fun i : Fin k => (shoupBinField k hk).toBits (a ^ (2 ^ i.val))) := by
  change (recordIterates (shoupSquareStateProg : (Unary × BitStr) → (Unary × BitStr))
    (unary k) (unary k, (shoupBinField k hk).toBits a)).map Prod.snd = _
  simp only [recordIterates, length_unary, List.map_ofFn, shoupSquareStateProg_iterate_correct]
  rfl

/-- Evaluate a linearized polynomial from its cyclic coefficient vector. -/
def shoupActionProg : PolyTimeFun (Unary × BitStr × BitStr) BitStr :=
  let orbit := shoupOrbitProg.comp (fst.pair (snd.comp snd))
  applyBitsProg.comp ((transposeBitsProg.comp (fst.pair orbit)).pair (fst.comp snd))

theorem shoupActionProg_correct (k : ℕ) (hk : 1 ≤ k) [NeZero k]
    (z : AddMonoidAlgebra (ZMod 2) (Fin k)) (a : (shoupBinField k hk).carrier) :
    shoupActionProg (unary k, vectorBits (groupCoordinates k z), (shoupBinField k hk).toBits a) =
      (shoupBinField k hk).toBits (shoupFrobeniusAction k hk z a) := by
  let A : Matrix (Fin k) (Fin k) (ZMod 2) :=
    fun j i => shoupCoordinateEquiv k hk (a ^ (2 ^ j.val)) i
  have ho : shoupOrbitProg (unary k, (shoupBinField k hk).toBits a) = matrixBits A := by
    rw [shoupOrbitProg_correct]
    unfold matrixBits
    congr 1
    funext j
    exact (shoupCoordinateEquiv_encoding k hk _).symm
  change applyBits (transposeBits (unary k).length
    (shoupOrbitProg (unary k, (shoupBinField k hk).toBits a)))
      (vectorBits (groupCoordinates k z)) = _
  rw [length_unary, ho, transposeBits_matrixBits, applyBits_matrixBits,
    ← shoupCoordinateEquiv_encoding, shoupFrobeniusAction_apply, map_sum]
  congr 1
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply,
    map_smul, Pi.smul_apply, smul_eq_mul, A, groupCoordinates_apply]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

end MIPRE.SAT

end

end

/- MIPRE.Foundations.SAT.NormalElementProg -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # A polynomial-time constructor of a normal basis -/

noncomputable section

namespace MIPRE.SAT

open Cost Cost.PolyTimeFun LowDegree LowDegree.BinaryLinear Polynomial

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

def shoupZeroProg : PolyTimeFun Unary BitStr := map (const false)

theorem shoupZeroProg_correct (k : ℕ) (hk : 1 ≤ k) :
    shoupZeroProg (unary k) = (shoupBinField k hk).toBits 0 := by
  rw [← shoupCoordinateEquiv_encoding, map_zero]
  change (unary k).map (fun _ => false) = vectorBits (0 : Fin k → ZMod 2)
  apply List.ext_getElem
  · simp [vectorBits]
  · intro i hi hj
    simp [vectorBits, bit]

theorem shoupNonzeroRow_correct (k : ℕ) (hk : 1 ≤ k) (a : (shoupBinField k hk).carrier) :
    nonzeroRow ((shoupBinField k hk).toBits a) = decide (a ≠ 0) := by
  rw [← shoupCoordinateEquiv_encoding]
  unfold nonzeroRow
  rw [zeroRow_vectorBits, ← (shoupCoordinateEquiv k hk).map_zero]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact not_congr ((vectorBits_injective (k := k)).eq_iff.trans
    (shoupCoordinateEquiv k hk).injective.eq_iff)

theorem shoupXorBits_correct (k : ℕ) (hk : 1 ≤ k) (a b : (shoupBinField k hk).carrier) :
    BinaryPolynomial.xorBits ((shoupBinField k hk).toBits a) ((shoupBinField k hk).toBits b) =
      (shoupBinField k hk).toBits (a + b) := by
  simp only [← shoupCoordinateEquiv_encoding, xorBits_vectorBits, map_add]

def selectNonzeroStep : PolyTimeFun (BitStr × BitStr) BitStr :=
  ite (nonzeroRowProg.comp snd) snd fst

/-- Scan right to left, retaining each nonzero row; the result is the first such row. -/
def firstNonzeroBitsProg : PolyTimeFun (List BitStr × BitStr) BitStr :=
  congr ((foldlAdd selectNonzeroStep X (by
    intro s a
    change esize (if nonzeroRow a then a else s) ≤ esize s + X.eval (esize a)
    rw [eval_X]
    split <;> omega)).comp ((PolyTimeFun.reverse.comp fst).pair snd))
    (fun p => p.1.foldr (fun a s => if nonzeroRow a then a else s) p.2) (by
      intro p
      change p.1.reverse.foldl (fun s a => if nonzeroRow a then a else s) p.2 = _
      exact List.foldr_eq_foldl_reverse.symm)

theorem firstNonzeroBitsProg_correct (k : ℕ) (hk : 1 ≤ k)
    (l : List (shoupBinField k hk).carrier) :
    firstNonzeroBitsProg (l.map (shoupBinField k hk).toBits, (shoupBinField k hk).toBits 0) =
      (shoupBinField k hk).toBits (firstNonzero l) := by
  change (l.map (shoupBinField k hk).toBits).foldr
    (fun a s => if nonzeroRow a then a else s) _ = _
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.foldr_cons, shoupNonzeroRow_correct, ih]
    by_cases ha : a = 0 <;> simp [ha, firstNonzero]

/-- Apply the supplied projection to each vector of the polynomial basis. -/
def shoupProjectionImagesProg : PolyTimeFun (Unary × BitStr) (List BitStr) :=
  (mapWith (shoupActionProg.comp ((fst.comp snd).pair ((snd.comp snd).pair fst)))).comp
    ((identityBitsProg.comp fst).pair (PolyTimeFun.id _))

theorem shoupProjectionImagesProg_correct (k : ℕ) (hk : 1 ≤ k) [NeZero k]
    (e : AddMonoidAlgebra (ZMod 2) (Fin k)) :
    shoupProjectionImagesProg (unary k, vectorBits (groupCoordinates k e)) =
      List.ofFn (fun j => (shoupBinField k hk).toBits
        (shoupFrobeniusAction k hk e (shoupPowerBasis k hk j))) := by
  have hu : identityBits k = List.ofFn (fun j => (shoupBinField k hk).toBits (shoupPowerBasis k hk j)) := by
    apply List.ext_getElem
    · simp [identityBits]
    · intro j hj hj'
      have hjk : j < k := by simpa [identityBits] using hj
      simp only [identityBits, List.getElem_map, List.getElem_range, List.getElem_ofFn]
      exact (shoupPowerBasis_encoding k hk (⟨j, hjk⟩ : Fin k)).symm
  change (identityBits (unary k).length).map
    (fun a => shoupActionProg (unary k, vectorBits (groupCoordinates k e), a)) = _
  rw [length_unary, hu, List.map_ofFn]
  congr 1
  funext j
  exact shoupActionProg_correct k hk e _

def shoupProjectedVectorProg : PolyTimeFun (Unary × BitStr) BitStr :=
  firstNonzeroBitsProg.comp (shoupProjectionImagesProg.pair (shoupZeroProg.comp fst))

theorem shoupProjectedVectorProg_correct (k : ℕ) (hk : 1 ≤ k) [NeZero k]
    (e : AddMonoidAlgebra (ZMod 2) (Fin k)) :
    shoupProjectedVectorProg (unary k, vectorBits (groupCoordinates k e)) =
      (shoupBinField k hk).toBits (shoupProjectedVector k hk e) := by
  change firstNonzeroBitsProg
    (shoupProjectionImagesProg (unary k, vectorBits (groupCoordinates k e)),
      shoupZeroProg (unary k)) = _
  rw [shoupProjectionImagesProg_correct k hk, shoupZeroProg_correct k hk]
  rw [show List.ofFn (fun j => (shoupBinField k hk).toBits
      (shoupFrobeniusAction k hk e (shoupPowerBasis k hk j))) =
    (List.ofFn (fun j => shoupFrobeniusAction k hk e (shoupPowerBasis k hk j))).map
      (shoupBinField k hk).toBits by rw [List.map_ofFn]; rfl]
  exact firstNonzeroBitsProg_correct k hk _

theorem shoupArithmeticFold_add_correct (k : ℕ) (hk : 1 ≤ k)
    (l : List (shoupBinField k hk).carrier) (a : (shoupBinField k hk).carrier) (p : BitStr) :
    BinaryPolynomial.arithmeticFold false p ((shoupBinField k hk).toBits a)
      (l.map (shoupBinField k hk).toBits) = (shoupBinField k hk).toBits (a + l.sum) := by
  induction l generalizing a with
  | nil => simp [BinaryPolynomial.arithmeticFold]
  | cons b l ih =>
    rw [List.map_cons, BinaryPolynomial.arithmeticFold_cons]
    simp only [Bool.false_eq_true, if_false]
    rw [shoupXorBits_correct, ih, List.sum_cons, add_assoc]

def shoupSumProg : PolyTimeFun (Unary × List BitStr) BitStr :=
  let zero := shoupZeroProg.comp fst
  (BinaryPolynomial.arithmeticFoldProg false).comp (zero.pair (zero.pair snd))

theorem shoupSumProg_correct (k : ℕ) (hk : 1 ≤ k) (l : List (shoupBinField k hk).carrier) :
    shoupSumProg (unary k, l.map (shoupBinField k hk).toBits) =
      (shoupBinField k hk).toBits l.sum := by
  change BinaryPolynomial.arithmeticFold false (shoupZeroProg (unary k))
    (shoupZeroProg (unary k)) (l.map (shoupBinField k hk).toBits) = _
  rw [shoupZeroProg_correct k hk, shoupArithmeticFold_add_correct, zero_add]

/-- Compute all primitive projections, select their first nonzero images, and sum them. -/
def shoupNormalElementProg : PolyTimeFun Unary BitStr :=
  let images := (mapWith (shoupProjectedVectorProg.comp (snd.pair fst))).comp
    (groupComponentsProg.pair (PolyTimeFun.id _))
  shoupSumProg.comp ((PolyTimeFun.id _).pair images)

theorem shoupNormalElementProg_correct (k : ℕ) (hk : 1 ≤ k) [NeZero k] :
    shoupNormalElementProg (unary k) = (shoupBinField k hk).toBits (shoupNormalElement k hk) := by
  change shoupSumProg (unary k, (groupComponentsProg (unary k)).map
    (fun e => shoupProjectedVectorProg (unary k, e))) = _
  rw [groupComponentsProg_correct, List.map_map]
  simp only [Function.comp_def, shoupProjectedVectorProg_correct k hk]
  rw [show (groupComponents k).map (fun e => (shoupBinField k hk).toBits (shoupProjectedVector k hk e)) =
    ((groupComponents k).map (shoupProjectedVector k hk)).map (shoupBinField k hk).toBits by
      rw [List.map_map]; rfl, shoupSumProg_correct]
  congr 1
  simp [shoupNormalElement, List.get_eq_getElem]

/-- Print the constructed normal basis in Frobenius order. -/
def shoupNormalBasisProg : PolyTimeFun Unary (List BitStr) :=
  shoupOrbitProg.comp ((PolyTimeFun.id _).pair shoupNormalElementProg)

theorem shoupNormalBasisProg_correct (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k) :
    shoupNormalBasisProg (unary k) =
      List.ofFn (fun i => (shoupBinField k hk).toBits (shoupNormalBasis k hk hodd i)) := by
  change shoupOrbitProg (unary k, shoupNormalElementProg (unary k)) = _
  rw [shoupNormalElementProg_correct k hk, shoupOrbitProg_correct]
  simp only [shoupNormalBasis_apply]

end MIPRE.SAT

end

end


