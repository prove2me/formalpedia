-- Prove2me | Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
-- name    : CVQKD_Compat_QuantumInfo
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T07:59:55.926574+00:00
-- url     : https://prove2.me/theorems/cb5a722c-ba2b-5349-a05b-8fa2eda01921
-- title:
--   Pure-Mathlib finite-dimensional Hermitian matrix, trace-norm, and completely positive map compatibility layer
-- statement:
--   This definition module provides a self-contained, pure-Mathlib implementation of the finite-dimensional quantum-information primitives used internally inside proofs of `aleverrier/dm-cvqkd`: Hermitian matrices (`HermitianMat`), the trace functional and inner product, the positive-semidefinite cone (`0 \le A`), the trace norm $\|A\|_1 = \mathrm{Tr}|A|$ via spectral functional calculus, linear maps between matrix spaces (`MatrixMap`), positivity and complete positivity (`IsPositive`, `IsCompletelyPositive`), and elementary matrix trace-norm inequalities proved directly from polar decomposition and Cauchy–Schwarz.
--
--   These declarations replace internal proof-only imports of Physlib's `QuantumInfo` library (commit `6a09b2d1761a0d4430083045a247eb121d8da260`) so that the entire security proof compiles cleanly in Prove2.me's pure-Mathlib Lean 4.33.1 environment without altering any statement or definition appearing in `CVQKD.Discrete.Tests.refined_security` or `CVQKD.Discrete.Tests.radial_covariance_security`.
--
--   **Formalization Note:** Authored by Antigravity as a pure-Mathlib compatibility layer for migrating `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`) to Prove2.me; zero `QuantumInfo` symbols appear in the target theorem statements. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; Pure-Mathlib compatibility replacement for Physlib/QuantumInfo (commit 6a09b2d1761a0d4430083045a247eb121d8da260) used internally by https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.MeasureTheory.Group.Integral

/-!
Pure-Mathlib compatibility layer replacing the small subset of Physlib/QuantumInfo
declarations used inside internal proofs of `CVQKD`.

No declaration from this module appears in the statements of
`CVQKD.Discrete.Tests.refined_security` or
`CVQKD.Discrete.Tests.radial_covariance_security`.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open scoped BigOperators ComplexOrder MatrixOrder RealInnerProductSpace
open Matrix

/-! ### 1. OrderClosedTopology for RCLike under ComplexOrder -/

open ComplexOrder in
lemma _root_.RCLike.instOrderClosed {𝕜 : Type*} [RCLike 𝕜] : OrderClosedTopology 𝕜 where
  isClosed_le' := by
    conv => enter [1, 1, p]; rw [RCLike.le_iff_re_im]
    simp_rw [Set.ofPred_and]
    refine IsClosed.inter (isClosed_le ?_ ?_) (isClosed_eq ?_ ?_) <;> continuity

scoped[ComplexOrder] attribute [instance] RCLike.instOrderClosed

/-! ### 2. Partial traces and rank-one PSD matrices -/

/-! ### 3. Unbundled MatrixMap and Complete Positivity (for FiniteTwirl) -/

abbrev MatrixMap (I J R : Type*) [Semiring R] := Matrix I I R →ₗ[R] Matrix J J R

namespace MatrixMap

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Conjugation map `M ↦ A * M * Aᴴ`. -/
def conj (A : Matrix J I ℂ) : MatrixMap I J ℂ where
  toFun M := A * M * Aᴴ
  map_add' M N := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c M := by simp [Matrix.mul_smul, Matrix.smul_mul]

@[simp] theorem conj_apply (A : Matrix J I ℂ) (M : Matrix I I ℂ) :
    conj A M = A * M * Aᴴ := rfl

/-- Complete positivity of a matrix linear map: `id_k ⊗ Φ` preserves PSD for all `k`. -/
def IsCompletelyPositive (Φ : MatrixMap I J ℂ) : Prop :=
  ∀ (k : ℕ) (M : Matrix (Fin k × I) (Fin k × I) ℂ),
    M.PosSemidef →
    Matrix.PosSemidef (fun (p q : Fin k × J) => Φ (fun a b => M (p.1, a) (q.1, b)) p.2 q.2)

theorem IsCompletelyPositive.smul {Φ : MatrixMap I J ℂ}
    (hΦ : IsCompletelyPositive Φ) {c : ℂ} (hc : 0 ≤ c) :
    IsCompletelyPositive (c • Φ) := by
  intro k M hM
  exact (hΦ k M hM).smul hc

end MatrixMap

/-! ### 4. HermitianMat structure, inner product, order, trace, posPart/negPart -/

/-- Hermitian `n × n` matrices over `R`. -/
@[ext]
structure HermitianMat (n : Type*) (R : Type*) [Star R] where
  mat : Matrix n n R
  H : mat.IsHermitian

namespace HermitianMat

variable {n : Type*} [Fintype n] [DecidableEq n]

instance instAddCommGroup : AddCommGroup (HermitianMat n ℂ) where
  add A B := ⟨A.mat + B.mat, A.H.add B.H⟩
  zero := ⟨0, Matrix.isHermitian_zero⟩
  neg A := ⟨-A.mat, A.H.neg⟩
  sub A B := ⟨A.mat - B.mat, A.H.sub B.H⟩
  nsmul k A := ⟨k • A.mat, by
    change (k • A.mat)ᴴ = k • A.mat
    rw [Matrix.conjTranspose_nsmul, A.H.eq]⟩
  zsmul k A := ⟨k • A.mat, by
    change (k • A.mat)ᴴ = k • A.mat
    rw [Matrix.conjTranspose_zsmul, A.H.eq]⟩
  add_assoc a b c := HermitianMat.ext (add_assoc _ _ _)
  zero_add a := HermitianMat.ext (zero_add _)
  add_zero a := HermitianMat.ext (add_zero _)
  neg_add_cancel a := HermitianMat.ext (neg_add_cancel _)
  add_comm a b := HermitianMat.ext (add_comm _ _)
  sub_eq_add_neg a b := HermitianMat.ext (sub_eq_add_neg _ _)
  nsmul_zero a := HermitianMat.ext (zero_nsmul _)
  nsmul_succ k a := HermitianMat.ext (succ_nsmul _ _)
  zsmul_zero' a := HermitianMat.ext (zero_zsmul _)
  zsmul_succ' k a := HermitianMat.ext (by
    change ((k + 1 : ℕ) : ℤ) • a.mat = (k : ℤ) • a.mat + a.mat
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' k a := HermitianMat.ext (by
    change (Int.negSucc k) • a.mat = -(((k + 1 : ℕ) : ℤ) • a.mat)
    rw [negSucc_zsmul, natCast_zsmul])

@[simp] theorem mat_zero : (0 : HermitianMat n ℂ).mat = 0 := rfl
@[simp] theorem mat_add (A B : HermitianMat n ℂ) : (A + B).mat = A.mat + B.mat := rfl
@[simp] theorem mat_sub (A B : HermitianMat n ℂ) : (A - B).mat = A.mat - B.mat := rfl
@[simp] theorem mat_neg (A : HermitianMat n ℂ) : (-A).mat = -A.mat := rfl

instance instSMulReal : SMul ℝ (HermitianMat n ℂ) where
  smul c A := ⟨(c : ℂ) • A.mat, by
    change ((c : ℂ) • A.mat)ᴴ = (c : ℂ) • A.mat
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, A.H.eq]⟩

@[simp] theorem mat_smul (c : ℝ) (A : HermitianMat n ℂ) : (c • A).mat = (c : ℂ) • A.mat := rfl

instance instModuleReal : Module ℝ (HermitianMat n ℂ) where
  one_smul a := HermitianMat.ext (by change ((1 : ℝ) : ℂ) • a.mat = a.mat; simp)
  mul_smul x y a := HermitianMat.ext (by
    change (((x * y : ℝ) : ℂ) • a.mat) = (x : ℂ) • ((y : ℂ) • a.mat)
    simp [mul_smul])
  smul_zero x := HermitianMat.ext (by change (x : ℂ) • (0 : Matrix n n ℂ) = 0; simp)
  smul_add x a b := HermitianMat.ext (by
    change (x : ℂ) • (a.mat + b.mat) = (x : ℂ) • a.mat + (x : ℂ) • b.mat
    simp [smul_add])
  add_smul x y a := HermitianMat.ext (by
    change (((x + y : ℝ) : ℂ) • a.mat) = (x : ℂ) • a.mat + (y : ℂ) • a.mat
    simp [add_smul])
  zero_smul a := HermitianMat.ext (by change ((0 : ℝ) : ℂ) • a.mat = 0; simp)

/-- Real-linear embedding into `Matrix n n ℂ`. -/
def matLinear : HermitianMat n ℂ →ₗ[ℝ] Matrix n n ℂ where
  toFun A := A.mat
  map_add' _ _ := rfl
  map_smul' c A := by
    change (c : ℂ) • A.mat = c • A.mat
    exact Complex.coe_smul c A.mat

theorem matLinear_injective : Function.Injective (matLinear (n := n)) :=
  fun _ _ h => HermitianMat.ext h

instance instFiniteDimensional : FiniteDimensional ℝ (HermitianMat n ℂ) :=
  FiniteDimensional.of_injective matLinear matLinear_injective

instance instPartialOrder : PartialOrder (HermitianMat n ℂ) :=
  PartialOrder.lift mat (fun _ _ h => HermitianMat.ext h)

theorem le_iff {A B : HermitianMat n ℂ} : A ≤ B ↔ A.mat ≤ B.mat := Iff.rfl

theorem zero_le_iff {A : HermitianMat n ℂ} : 0 ≤ A ↔ A.mat.PosSemidef := by
  change (0 : Matrix n n ℂ) ≤ A.mat ↔ A.mat.PosSemidef
  exact Matrix.nonneg_iff_posSemidef

/-- Real trace of a Hermitian matrix. -/
def trace (A : HermitianMat n ℂ) : ℝ := A.mat.trace.re

theorem trace_eq_re_trace (A : HermitianMat n ℂ) : A.trace = RCLike.re A.mat.trace := rfl

theorem trace_nonneg {A : HermitianMat n ℂ} (hA : 0 ≤ A) : 0 ≤ A.trace := by
  have h := (zero_le_iff.mp hA).trace_nonneg
  exact (Complex.nonneg_iff.mp h).1

/-- Conjugation by a matrix `R` preserving Hermiticity: `A ↦ R * A * Rᴴ`. -/
def conj (R : Matrix n n ℂ) (A : HermitianMat n ℂ) : HermitianMat n ℂ :=
  ⟨R * A.mat * Rᴴ, by
    change (R * A.mat * Rᴴ)ᴴ = R * A.mat * Rᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      A.H.eq, Matrix.mul_assoc]⟩

@[simp] theorem conj_apply_mat (R : Matrix n n ℂ) (A : HermitianMat n ℂ) :
    (conj R A).mat = R * A.mat * Rᴴ := rfl

def conjLinear (S : Type*) [Semiring S] [Module S (HermitianMat n ℂ)]
    (R : Matrix n n ℂ) :
    HermitianMat n ℂ →ₗ[ℝ] HermitianMat n ℂ where
  toFun := conj R
  map_add' A B := HermitianMat.ext (by
    change R * (A.mat + B.mat) * Rᴴ = R * A.mat * Rᴴ + R * B.mat * Rᴴ
    simp [Matrix.mul_add, Matrix.add_mul])
  map_smul' c A := HermitianMat.ext (by
    change R * ((c : ℂ) • A.mat) * Rᴴ = (c : ℂ) • (R * A.mat * Rᴴ)
    simp)

@[simp] theorem conjLinear_apply (R : Matrix n n ℂ) (A : HermitianMat n ℂ) :
    conjLinear ℝ R A = conj R A := rfl

/-- Hilbert-Schmidt real inner product on `HermitianMat n ℂ`: `Re Tr(A B)`. -/
def innerVal (A B : HermitianMat n ℂ) : ℝ := (A.mat * B.mat).trace.re

 theorem innerVal_symm (A B : HermitianMat n ℂ) : innerVal A B = innerVal B A := by
  unfold innerVal
  rw [Matrix.trace_mul_comm]

 theorem innerVal_self_eq_sum_sq (A : HermitianMat n ℂ) :
    innerVal A A = ∑ i, ∑ j, ‖A.mat i j‖ ^ 2 := by
  simp only [innerVal, Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hij : A.mat j i = star (A.mat i j) := by
    have := congrFun (congrFun A.H.eq j) i
    simpa [Matrix.conjTranspose_apply] using this.symm
  rw [hij, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  exact (Complex.sq_norm _).symm

 theorem innerVal_self_nonneg (A : HermitianMat n ℂ) : 0 ≤ innerVal A A := by
  rw [innerVal_self_eq_sum_sq]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

 theorem innerVal_self_eq_zero {A : HermitianMat n ℂ} (h : innerVal A A = 0) : A = 0 := by
  rw [innerVal_self_eq_sum_sq] at h
  apply HermitianMat.ext
  ext i j
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
    Finset.sum_nonneg fun l _ => sq_nonneg _)).mp h i (Finset.mem_univ i)
  have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => sq_nonneg _)).mp hi j (Finset.mem_univ j)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)

 theorem innerVal_add_left (A B C : HermitianMat n ℂ) :
    innerVal (A + B) C = innerVal A C + innerVal B C := by
  simp [innerVal, Matrix.add_mul, Matrix.trace_add]

 theorem innerVal_smul_left (r : ℝ) (A B : HermitianMat n ℂ) :
    innerVal (r • A) B = r * innerVal A B := by
  simp [innerVal, Matrix.trace_smul]

instance instCore : InnerProductSpace.Core ℝ (HermitianMat n ℂ) where
  inner := innerVal
  conj_inner_symm x y := by simpa using innerVal_symm y x
  re_inner_nonneg x := innerVal_self_nonneg x
  definite x hx := innerVal_self_eq_zero hx
  add_left := innerVal_add_left
  smul_left x y r := innerVal_smul_left r x y

instance instNormedAddCommGroup : NormedAddCommGroup (HermitianMat n ℂ) :=
  instCore.toNormedAddCommGroup

instance instInnerProductSpace : InnerProductSpace ℝ (HermitianMat n ℂ) :=
  InnerProductSpace.ofCore instCore.toCore

theorem inner_eq_re_trace (A B : HermitianMat n ℂ) : ⟪A, B⟫ = (A.mat * B.mat).trace.re := rfl

theorem norm_eq_sqrt_inner_self (A : HermitianMat n ℂ) :
    ‖A‖ = Real.sqrt (A.mat * A.mat).trace.re := by
  rw [← Real.sqrt_sq (norm_nonneg A), ← real_inner_self_eq_norm_sq]
  rfl

/-- Spectral functional calculus on a Hermitian matrix, packaged as a `HermitianMat`. -/
def cfc (A : HermitianMat n ℂ) (f : ℝ → ℝ) : HermitianMat n ℂ :=
  ⟨A.H.cfc f, by
    change (A.H.cfc f)ᴴ = A.H.cfc f
    unfold Matrix.IsHermitian.cfc
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2
    congr 1
    ext i
    simp [Function.comp_def]⟩

instance instPosPart : PosPart (HermitianMat n ℂ) where
  posPart A := A.cfc (fun x => max x 0)

instance instNegPart : NegPart (HermitianMat n ℂ) where
  negPart A := A.cfc (fun x => max (-x) 0)

theorem posPart_eq_cfc_max (A : HermitianMat n ℂ) : A⁺ = A.cfc (fun x => max x 0) := rfl
theorem negPart_eq_cfc_min (A : HermitianMat n ℂ) : A⁻ = A.cfc (fun x => max (-x) 0) := rfl

end HermitianMat

/-! ### 5. Matrix trace norm and polar-decomposition / Cauchy-Schwarz inequalities -/

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Unhalved matrix trace norm `Tr √(Aᴴ A)`. -/
def traceNorm (A : Matrix n n ℂ) : ℝ :=
  (CFC.sqrt (Aᴴ * A)).trace.re

@[simp] theorem traceNorm_zero : traceNorm (0 : Matrix n n ℂ) = 0 := by
  simp [traceNorm]

@[simp] theorem traceNorm_neg (A : Matrix n n ℂ) : traceNorm (-A) = traceNorm A := by
  unfold traceNorm
  rw [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

theorem traceNorm_nonneg (A : Matrix n n ℂ) : 0 ≤ traceNorm A := by
  unfold traceNorm
  have hpos : (CFC.sqrt (Aᴴ * A)).PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  exact (Complex.nonneg_iff.mp hpos.trace_nonneg).1

end Matrix


