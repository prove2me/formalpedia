-- Prove2me | solution 1 for RMT.matrixBernstein_trace_exp_nonneg_ae_of_sum_isHermitian_ae
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:03:15.960315+00:00
-- url     : https://prove2.me/submissions/939e1ec7-38e8-4e91-965f-ee1a75347634

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
import Theorems.hex_50.hex_2f.Thm_RMT_trace_exp_nonneg_of_isHermitian
import Theorems.hex_f4.hex_c3.Thm_Matrix_matrixEntryContinuousLinearMap_apply
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
import Theorems.hex_94.hex_cb.Thm_Matrix_traceRightMulLinearMap_apply
attribute [local simp] Matrix.matrixEntryContinuousLinearMap_apply
attribute [local simp] Matrix.singularValues_toEuclideanLin
attribute [local simp] Matrix.traceRightMulLinearMap_apply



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
    {μ : Measure Ω} {X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    (hXsum : ∀ᵐ ω ∂μ, (matrixBernsteinSum X ω).IsHermitian) (l : ℝ) :
    0 ≤ᵐ[μ] fun ω =>
      Matrix.trace (NormedSpace.exp (l • matrixBernsteinSum X ω)) := by
  filter_upwards [hXsum] with ω hω
  have hl : IsSelfAdjoint l := by
    rw [isSelfAdjoint_iff]
    simp
  exact trace_exp_nonneg_of_isHermitian (hω.smul hl)
end RMT
