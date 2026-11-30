-- Prove2me | solution 1 for SYK.MatrixAnalysis.PositiveTrace.norm_trace_comp_positive_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:37:45.553951+00:00
-- url     : https://prove2.me/submissions/651d493f-3000-4fac-978b-59e0ac78dea1

module
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Definitions.hex_d3.hex_2c.Def_SYK_Analysis_Matrix_SingularValues
public import Definitions.hex_82.hex_a8.Def_SYK_Analysis_Matrix_TraceExponential

set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open scoped BigOperators InnerProductSpace
open SYK SYK.MatrixAnalysis SYK.MatrixAnalysis.PositiveTrace
variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
namespace SYK.MatrixAnalysis.PositiveTrace
theorem _root_.solution (P B : E →ₗ[𝕜] E) (hP : P.IsPositive) :
    ‖LinearMap.trace 𝕜 E (B ∘ₗ P)‖ ≤
      ‖B.toContinuousLinearMap‖ *
        (∑ i : Fin (Module.finrank 𝕜 E), hP.isSymmetric.eigenvalues rfl i) := by
  let b := hP.isSymmetric.eigenvectorBasis rfl
  rw [LinearMap.trace_eq_sum_inner (B ∘ₗ P) b]
  calc
    ‖∑ i, ⟪b i, (B ∘ₗ P) (b i)⟫_𝕜‖ ≤
        ∑ i, ‖⟪b i, (B ∘ₗ P) (b i)⟫_𝕜‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖B.toContinuousLinearMap‖ * hP.isSymmetric.eigenvalues rfl i := by
      apply Finset.sum_le_sum
      intro i _
      rw [LinearMap.comp_apply, hP.isSymmetric.apply_eigenvectorBasis]
      simp only [map_smul, inner_smul_right]
      have hinner := norm_inner_le_norm (𝕜 := 𝕜) (b i) (B (b i))
      have hb : ‖b i‖ = 1 := b.norm_eq_one i
      rw [hb, one_mul] at hinner
      have hB : ‖B (b i)‖ ≤ ‖B.toContinuousLinearMap‖ := by
        simpa [hb] using B.toContinuousLinearMap.le_opNorm (b i)
      rw [norm_mul, RCLike.norm_ofReal,
        abs_of_nonneg (hP.nonneg_eigenvalues rfl i)]
      simpa [mul_comm] using
        mul_le_mul_of_nonneg_right (hinner.trans hB) (hP.nonneg_eigenvalues rfl i)
    _ = ‖B.toContinuousLinearMap‖ *
          (∑ i, hP.isSymmetric.eigenvalues rfl i) := by
      rw [Finset.mul_sum]
end SYK.MatrixAnalysis.PositiveTrace
