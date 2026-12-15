-- Prove2me | solution 1 for TraceNormBasics.traceNorm_of_isDensityMatrix
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T03:00:05.837131+00:00
-- url     : https://prove2.me/submissions/599d564d-d8ab-4ecc-aff0-63df64dffcde

import Mathlib
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information

/-!
# Foundations for the library's trace norm

`QAlgorithms.traceNorm M = (cfc Real.sqrt (Mᴴ * M)).trace.re` has no proved facts anywhere in the
corpus, which blocks every quantitative use of it and of the diamond norm built on top of it.
This file proves the first ones: the value on a positive semidefinite matrix, on a density
matrix, nonnegativity, and the value at zero and at the identity.
-/

namespace QKDTraceNorm

open scoped Matrix ComplexOrder MatrixOrder NNReal

open QAlgorithms

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a positive semidefinite `A`, the matrix `cfc Real.sqrt (Aᴴ * A)` is `A` itself: the
square root undoes the square. -/
theorem cfc_sqrt_conjTranspose_mul_self {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    cfc Real.sqrt (Aᴴ * A) = A := by
  have hherm : Aᴴ = A := hA.isHermitian.eq
  have hle : (0 : Matrix ι ι ℂ) ≤ A := hA.nonneg
  have hsq : (0 : Matrix ι ι ℂ) ≤ A ^ 2 := (hA.pow 2).nonneg
  have hcongr : cfc Real.sqrt (A ^ 2)
      = cfc (fun x : ℝ => ((NNReal.sqrt x.toNNReal : ℝ≥0) : ℝ)) (A ^ 2) := by
    refine cfc_congr ?_
    intro x hx
    have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg hsq hx
    simp only []
    rw [Real.coe_sqrt, Real.coe_toNNReal x hx0]
  rw [hherm, ← sq, hcongr, ← cfc_nnreal_eq_real NNReal.sqrt (A ^ 2) hsq,
    ← CFC.sqrt_eq_cfc, CFC.sqrt_sq A hle]

/-- On positive semidefinite matrices the trace norm is the trace. -/
theorem traceNorm_of_posSemidef {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    traceNorm A = A.trace.re := by
  rw [traceNorm, cfc_sqrt_conjTranspose_mul_self hA]

/-- A density matrix has trace norm one. -/
theorem traceNorm_of_isDensityMatrix {rho : Matrix ι ι ℂ} (hrho : IsDensityMatrix rho) :
    traceNorm rho = 1 := by
  rw [traceNorm_of_posSemidef hrho.1, hrho.2]
  norm_num

/-- The trace norm is nonnegative, with no hypothesis on the matrix. -/
theorem traceNorm_nonneg (A : Matrix ι ι ℂ) : 0 ≤ traceNorm A := by
  have hpos : (0 : Matrix ι ι ℂ) ≤ cfc Real.sqrt (Aᴴ * A) := by
    have hAA : (0 : Matrix ι ι ℂ) ≤ Aᴴ * A := (Matrix.posSemidef_conjTranspose_mul_self A).nonneg
    have : cfc Real.sqrt (Aᴴ * A) = CFC.sqrt (Aᴴ * A) := by
      rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real NNReal.sqrt (Aᴴ * A) hAA]
      refine cfc_congr ?_
      intro x hx
      have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg hAA hx
      simp only []
      rw [Real.coe_sqrt, Real.coe_toNNReal x hx0]
    rw [this]
    exact CFC.sqrt_nonneg _
  have := (Matrix.nonneg_iff_posSemidef.mp hpos).trace_nonneg
  exact (RCLike.nonneg_iff.mp this).1

@[simp] theorem traceNorm_zero : traceNorm (0 : Matrix ι ι ℂ) = 0 := by
  rw [traceNorm_of_posSemidef Matrix.PosSemidef.zero]
  simp

@[simp] theorem traceNorm_one : traceNorm (1 : Matrix ι ι ℂ) = Fintype.card ι := by
  rw [traceNorm_of_posSemidef Matrix.PosSemidef.one]
  simp

end QKDTraceNorm

noncomputable section

open scoped Matrix ComplexOrder

open QAlgorithms

theorem solution {iota : Type*} [Fintype iota] [DecidableEq iota]
    {rho : Matrix iota iota ℂ} (hrho : IsDensityMatrix rho) : traceNorm rho = 1 :=
  QKDTraceNorm.traceNorm_of_isDensityMatrix hrho

end
