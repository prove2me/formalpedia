-- Prove2me | solution 1 for RMT.trace_exp_smul_le_card_mul_exp_mul_norm_of_isHermitian
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:05:07.211212+00:00
-- url     : https://prove2.me/submissions/c863a92b-1918-402d-8c62-09e826571927

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
import Theorems.hex_97.hex_13.Thm_RMT_matrixLargestEigenvalue_of_isHermitian
import Theorems.hex_4d.hex_0f.Thm_RMT_trace_exp_le_card_mul_exp_norm_of_isHermitian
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
omit [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {n : ℕ}
    {V : Matrix (Fin n) (Fin n) ℝ} (hV : V.IsHermitian) {g : ℝ} (hg : 0 ≤ g) :
    Matrix.trace (NormedSpace.exp (g • V)) ≤ (n : ℝ) * Real.exp (g * ‖V‖) := by
  have hg_self : IsSelfAdjoint g := by
    rw [isSelfAdjoint_iff]
    simp
  have hle := trace_exp_le_card_mul_exp_norm_of_isHermitian (hV.smul hg_self)
  simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hg] using hle
end RMT
