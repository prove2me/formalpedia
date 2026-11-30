-- Prove2me | solution 1 for RMT.matrixBernstein_trace_exp_abs_le_ae_of_summands_isHermitian_norm_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:05:11.695399+00:00
-- url     : https://prove2.me/submissions/68161903-0022-4d43-b9d9-d8f9c4002a3e

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
import Theorems.hex_50.hex_2f.Thm_RMT_trace_exp_nonneg_of_isHermitian
import Theorems.hex_97.hex_13.Thm_RMT_matrixLargestEigenvalue_of_isHermitian
import Theorems.hex_4d.hex_0f.Thm_RMT_trace_exp_le_card_mul_exp_norm_of_isHermitian
import Theorems.hex_43.hex_02.Thm_RMT_matrixBernsteinSum_isHermitian_ae
import Theorems.hex_b9.hex_98.Thm_RMT_matrixBernsteinSum_norm_le_ae
import Theorems.hex_f4.hex_c3.Thm_Matrix_matrixEntryContinuousLinearMap_apply
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
import Theorems.hex_94.hex_cb.Thm_Matrix_traceRightMulLinearMap_apply
attribute [local simp] Matrix.matrixEntryContinuousLinearMap_apply
attribute [local simp] Matrix.singularValues_toEuclideanLin
attribute [local simp] Matrix.traceRightMulLinearMap_apply


attribute [local simp] RMT.matrixLargestEigenvalue_of_isHermitian

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_71
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_72
namespace RMT
theorem _root_.solution {n N : ℕ}
    {μ : Measure Ω} {X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ} {K l : ℝ}
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (h_norm_bound : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ K) :
    ∀ᵐ ω ∂μ,
      |Matrix.trace (NormedSpace.exp (l • matrixBernsteinSum X ω))| ≤
        (n : ℝ) * Real.exp (|l| * ((N : ℝ) * K)) := by
  have hsum_symm := matrixBernsteinSum_isHermitian_ae (X := X) (μ := μ) hX_symmetric
  have hsum_norm := matrixBernsteinSum_norm_le_ae (X := X) (μ := μ) h_norm_bound
  filter_upwards [hsum_symm, hsum_norm] with ω hω_symm hω_norm
  have hl : IsSelfAdjoint l := by
    rw [isSelfAdjoint_iff]
    simp
  have hnonneg :
      0 ≤ Matrix.trace (NormedSpace.exp (l • matrixBernsteinSum X ω)) :=
    trace_exp_nonneg_of_isHermitian (hω_symm.smul hl)
  have htrace_le :
      Matrix.trace (NormedSpace.exp (l • matrixBernsteinSum X ω)) ≤
        (n : ℝ) * Real.exp ‖l • matrixBernsteinSum X ω‖ :=
    trace_exp_le_card_mul_exp_norm_of_isHermitian (hω_symm.smul hl)
  have hnorm_smul :
      ‖l • matrixBernsteinSum X ω‖ ≤ |l| * ((N : ℝ) * K) := by
    calc
      ‖l • matrixBernsteinSum X ω‖ = |l| * ‖matrixBernsteinSum X ω‖ := by
        simp [norm_smul, Real.norm_eq_abs]
      _ ≤ |l| * ((N : ℝ) * K) :=
        mul_le_mul_of_nonneg_left hω_norm (abs_nonneg l)
  have htrace_bound :
      Matrix.trace (NormedSpace.exp (l • matrixBernsteinSum X ω)) ≤
        (n : ℝ) * Real.exp (|l| * ((N : ℝ) * K)) :=
    htrace_le.trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hnorm_smul) (Nat.cast_nonneg n))
  simpa [abs_of_nonneg hnonneg] using htrace_bound
end RMT
