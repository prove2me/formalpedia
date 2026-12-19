-- Prove2me | solution 1 for Matrix.traceNorm_add_le
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:31.084938+00:00
-- url     : https://prove2.me/submissions/a7aa94e6-665d-4692-9431-06fa63ef942c

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Theorems.hex_61.hex_f4.Thm_Matrix_exists_unitary_polar

noncomputable section

section
/-!
Pure-Mathlib compatibility layer replacing the small subset of Physlib/QuantumInfo
declarations used inside internal proofs of `CVQKD`.

No declaration from this module appears in the statements of
`CVQKD.Discrete.Tests.refined_security` or
`CVQKD.Discrete.Tests.radial_covariance_security`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open scoped BigOperators ComplexOrder MatrixOrder RealInnerProductSpace
open Matrix

/-! ### 1. OrderClosedTopology for RCLike under ComplexOrder -/

scoped[ComplexOrder] attribute [instance] RCLike.instOrderClosed

/-! ### 2. Partial traces and rank-one PSD matrices -/

namespace Matrix

variable {X Q I : Type*} [Fintype X] [Fintype Q] [Fintype I]

end Matrix

/-! ### 3. Unbundled MatrixMap and Complete Positivity (for FiniteTwirl) -/

namespace MatrixMap

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

end MatrixMap

/-! ### 4. HermitianMat structure, inner product, order, trace, posPart/negPart -/

namespace HermitianMat

variable {n : Type*} [Fintype n] [DecidableEq n]

end HermitianMat

/-! ### 5. Matrix trace norm and polar-decomposition / Cauchy-Schwarz inequalities -/

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem unitary_conjTranspose_mul_self (U : Matrix.unitaryGroup n ℂ) :
    U.valᴴ * U.val = 1 := U.property.1

private theorem unitary_entry_norm_le_one (Q : Matrix.unitaryGroup n ℂ) (i : n) :
    ‖Q.val i i‖ ≤ 1 := by
  have hsum : ∑ j, ‖Q.val j i‖ ^ 2 = 1 := by
    have h1 := congrFun (congrFun (unitary_conjTranspose_mul_self Q) i) i
    have hre := congrArg Complex.re h1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.one_re, Complex.re_sum, RCLike.star_def] at hre
    rw [← hre]
    apply Finset.sum_congr rfl; intro j _
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  have hle : ‖Q.val i i‖ ^ 2 ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun j => ‖Q.val j i‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  calc
    ‖Q.val i i‖ = Real.sqrt (‖Q.val i i‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hle
    _ = 1 := Real.sqrt_one

/-- Key variational upper bound: for every matrix `M` and unitary `W`,
`Re Tr(Wᴴ * M) ≤ M.traceNorm`. -/
private theorem re_trace_unitary_mul_le_traceNorm (M : Matrix n n ℂ) (W : Matrix.unitaryGroup n ℂ) :
    (W.valᴴ * M).trace.re ≤ M.traceNorm := by
  obtain ⟨V, hV⟩ := exists_unitary_polar M
  let H := CFC.sqrt (Mᴴ * M)
  have hH : H.IsHermitian := (CFC.sqrt_nonneg (Mᴴ * M)).isSelfAdjoint
  have hP : H.PosSemidef := (CFC.sqrt_nonneg (Mᴴ * M)).posSemidef
  let U := hH.eigenvectorUnitary
  let D : Matrix n n ℂ := Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))
  have hspec : H = U.val * D * U.valᴴ := by
    simpa [U, D, Function.comp_def, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  let Q : Matrix.unitaryGroup n ℂ := U⁻¹ * (W⁻¹ * V) * U
  have hQval : Q.val = U.valᴴ * W.valᴴ * V.val * U.val := by
    simp [Q, Matrix.mul_assoc, Matrix.star_eq_conjTranspose]
  have htr : (W.valᴴ * M).trace = (Q.val * D).trace := by
    rw [hV, show CFC.sqrt (Mᴴ * M) = H from rfl, hspec, hQval]
    calc
      (W.valᴴ * (V.val * (U.val * D * U.valᴴ))).trace =
          ((W.valᴴ * V.val * U.val * D) * U.valᴴ).trace := by
        congr 1; simp only [Matrix.mul_assoc]
      _ = (U.valᴴ * (W.valᴴ * V.val * U.val * D)).trace := Matrix.trace_mul_comm _ _
      _ = (U.valᴴ * W.valᴴ * V.val * U.val * D).trace := by
        congr 1; simp only [Matrix.mul_assoc]
  have htrH : M.traceNorm = ∑ i, hH.eigenvalues i := by
    have h1 : M.traceNorm = H.trace.re := rfl
    rw [h1]
    have h2 : H.trace = D.trace := by
      rw [hspec, Matrix.trace_mul_cycle, unitary_conjTranspose_mul_self U, Matrix.one_mul]
    rw [h2, Matrix.trace_diagonal]
    simp
  rw [htr, htrH]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, D, Matrix.diagonal_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Complex.re_sum]
  apply Finset.sum_le_sum
  intro i _
  have heig : 0 ≤ hH.eigenvalues i := hP.eigenvalues_nonneg i
  have hq : ‖Q.val i i‖ ≤ 1 := unitary_entry_norm_le_one Q i
  have hre_q : (Q.val i i).re ≤ 1 := (Complex.re_le_norm _).trans hq
  have hre_mul : (Q.val i i * (hH.eigenvalues i : ℂ)).re = (Q.val i i).re * hH.eigenvalues i := by
    simp [Complex.mul_re]
  rw [hre_mul]
  exact mul_le_of_le_one_left heig hre_q
end Matrix
end

/-!
Pure-Mathlib compatibility layer replacing the small subset of Physlib/QuantumInfo
declarations used inside internal proofs of `CVQKD`.

No declaration from this module appears in the statements of
`CVQKD.Discrete.Tests.refined_security` or
`CVQKD.Discrete.Tests.radial_covariance_security`.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open scoped BigOperators ComplexOrder MatrixOrder RealInnerProductSpace
open Matrix
/-! ### 1. OrderClosedTopology for RCLike under ComplexOrder -/
/-! ### 2. Partial traces and rank-one PSD matrices -/
/-! ### 3. Unbundled MatrixMap and Complete Positivity (for FiniteTwirl) -/
/-! ### 4. HermitianMat structure, inner product, order, trace, posPart/negPart -/
/-! ### 5. Matrix trace norm and polar-decomposition / Cauchy-Schwarz inequalities -/
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem solution (A B : Matrix n n ℂ) :
    (A + B).traceNorm ≤ A.traceNorm + B.traceNorm := by
  obtain ⟨W, hW⟩ := exists_unitary_polar (A + B)
  have h1 : (A + B).traceNorm = (W.valᴴ * (A + B)).trace.re := by
    unfold traceNorm
    have heq : W.valᴴ * (A + B) = CFC.sqrt ((A + B)ᴴ * (A + B)) := by
      nth_rw 1 [hW]
      rw [← Matrix.mul_assoc, unitary_conjTranspose_mul_self W, Matrix.one_mul]
    rw [heq]
  rw [h1, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  exact add_le_add (re_trace_unitary_mul_le_traceNorm A W)
    (re_trace_unitary_mul_le_traceNorm B W)
