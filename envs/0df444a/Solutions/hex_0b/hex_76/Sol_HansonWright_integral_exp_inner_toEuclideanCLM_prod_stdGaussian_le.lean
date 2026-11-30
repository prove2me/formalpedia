-- Prove2me | solution 1 for HansonWright.integral_exp_inner_toEuclideanCLM_prod_stdGaussian_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:18:26.312514+00:00
-- url     : https://prove2.me/submissions/3feb3370-2ad1-4299-b644-ada1c051b364

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Theorems.hex_16.hex_97.Thm_HansonWright_integral_exp_innerSL_stdGaussian
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
import Theorems.hex_bb.hex_01.Thm_HansonWright_frobeniusNorm_sq
import Theorems.hex_c4.hex_d3.Thm_HansonWright_integral_exp_quadratic_stdGaussian_le
import Theorems.hex_2a.hex_dd.Thm_HansonWright_trace_adjoint_comp_toEuclideanCLM_eq_frobeniusNormSq
import Theorems.hex_22.hex_ef.Thm_HansonWright_eigenvalue_adjoint_comp_le_opNorm_sq
import Theorems.hex_a5.hex_15.Thm_HansonWright_integrable_exp_inner_toEuclideanCLM_prod_stdGaussian
import Theorems.hex_c9.hex_85.Thm_IsSubGaussianProcess_symm

attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.subtypeMask_apply

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal
noncomputable section
open HansonWright
variable {Ω : Type*} [MeasurableSpace Ω]
namespace HansonWright
theorem _root_.solution {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) {l : ℝ}
    (hsmall : (l ^ 2 / 2) * operatorNorm A ^ 2 * exp 1 ≤ 1 / 2) :
    ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        exp (l * inner ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) A p.1) p.2)
      ∂((stdGaussian (EuclideanSpace ℝ (Fin n))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin n)))) ≤
      exp (exp 1 ^ 2 * l ^ 2 * frobeniusNorm A ^ 2) := by
  let E := EuclideanSpace ℝ (Fin n)
  let γ : Measure E := stdGaussian E
  let T : E →L[ℝ] E := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let S : E →L[ℝ] E := ContinuousLinearMap.adjoint T ∘L T
  let hSpos : S.toLinearMap.IsPositive :=
    (ContinuousLinearMap.isPositive_adjoint_comp_self T).toLinearMap
  let f : E × E → ℝ := fun p => exp (l * inner ℝ (T p.1) p.2)
  have hf_int : Integrable f (γ.prod γ) :=
    integrable_exp_inner_toEuclideanCLM_prod_stdGaussian A (by
      exact lt_of_le_of_lt hsmall (by norm_num))
  have hθ_nonneg : 0 ≤ l ^ 2 / 2 := by positivity
  have hsmall_eig :
      ∀ i : Fin (Module.finrank ℝ E),
        (l ^ 2 / 2) * hSpos.isSymmetric.eigenvalues rfl i * exp 1 ≤ 1 / 2 := by
    intro i
    have heig_le : hSpos.isSymmetric.eigenvalues rfl i ≤ ‖T‖ ^ 2 := by
      simpa [S, hSpos] using eigenvalue_adjoint_comp_le_opNorm_sq T i
    have hcoef_nonneg : 0 ≤ l ^ 2 / 2 := by positivity
    have hstep :
        (l ^ 2 / 2) * hSpos.isSymmetric.eigenvalues rfl i * exp 1 ≤
          (l ^ 2 / 2) * ‖T‖ ^ 2 * exp 1 := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left heig_le hcoef_nonneg) (exp_nonneg 1)
    exact hstep.trans (by simpa [operatorNorm, T] using hsmall)
  have hsum_eq :
      (∑ i : Fin (Module.finrank ℝ E), hSpos.isSymmetric.eigenvalues rfl i) =
        frobeniusNormSq A := by
    have htrace_eigs :
        (LinearMap.trace ℝ E) S.toLinearMap =
          ∑ i : Fin (Module.finrank ℝ E), hSpos.isSymmetric.eigenvalues rfl i := by
      simpa using hSpos.isSymmetric.trace_eq_sum_eigenvalues
        (by rfl : Module.finrank ℝ E = Module.finrank ℝ E)
    have htrace_frob :
        (LinearMap.trace ℝ E) S.toLinearMap = frobeniusNormSq A := by
      simpa [E, S, T] using trace_adjoint_comp_toEuclideanCLM_eq_frobeniusNormSq A
    exact htrace_eigs.symm.trans htrace_frob
  have hinner_eq :
      (fun y : E => ∫ x : E, f (y, x) ∂γ) =ᵐ[γ]
        fun y : E => exp ((l ^ 2 / 2) * inner ℝ (S y) y) := by
    filter_upwards with y
    rw [integral_exp_innerSL_stdGaussian (E := E) (T y) l]
    have hnorm_sq : ‖T y‖ ^ 2 = inner ℝ (S y) y := by
      simpa [S] using ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_left T y
    rw [hnorm_sq]
    ring_nf
  calc
    ∫ p : E × E, f p ∂(γ.prod γ)
        = ∫ y : E, ∫ x : E, f (y, x) ∂γ ∂γ := by
          rw [integral_prod f hf_int]
    _ = ∫ y : E, exp ((l ^ 2 / 2) * inner ℝ (S y) y) ∂γ := by
          exact integral_congr_ae hinner_eq
    _ ≤ exp (2 * exp 1 ^ 2 * (l ^ 2 / 2) *
          (∑ i : Fin (Module.finrank ℝ E), hSpos.isSymmetric.eigenvalues rfl i)) :=
          integral_exp_quadratic_stdGaussian_le S hSpos hθ_nonneg hsmall_eig
    _ = exp (exp 1 ^ 2 * l ^ 2 * frobeniusNorm A ^ 2) := by
          rw [hsum_eq, frobeniusNorm_sq]
          congr 1
          ring
end HansonWright
