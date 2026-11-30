-- Prove2me | solution 1 for RMT.matrixBernsteinTraceMgf_le_of_trace_exp_variance_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:05:44.246136+00:00
-- url     : https://prove2.me/submissions/bfe5c143-b484-451a-9b53-fb456d1b648d

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
import Theorems.hex_97.hex_13.Thm_RMT_matrixLargestEigenvalue_of_isHermitian
import Theorems.hex_22.hex_a0.Thm_RMT_trace_exp_smul_le_card_mul_exp_mul_norm_of_isHermitian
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
    (μ : Measure Ω) (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) {K l : ℝ}
    (hV : (matrixBernsteinVarianceMatrix μ X).IsHermitian)
    (hg : 0 ≤ matrixBernsteinMgfRate K l)
    (htrace_bound :
      matrixBernsteinTraceMgf μ X l ≤
        Matrix.trace
          (NormedSpace.exp (matrixBernsteinMgfRate K l • matrixBernsteinVarianceMatrix μ X))) :
    matrixBernsteinTraceMgf μ X l ≤
      (n : ℝ) * Real.exp (matrixBernsteinMgfRate K l * matrixBernsteinVarianceProxy μ X) := by
  exact htrace_bound.trans
    (by
      simpa [matrixBernsteinVarianceProxy] using
        trace_exp_smul_le_card_mul_exp_mul_norm_of_isHermitian
          (n := n) hV (g := matrixBernsteinMgfRate K l) hg)
end RMT
