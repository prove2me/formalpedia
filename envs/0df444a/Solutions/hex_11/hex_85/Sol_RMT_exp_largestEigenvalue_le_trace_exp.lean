-- Prove2me | solution 1 for RMT.exp_largestEigenvalue_le_trace_exp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:03:29.722707+00:00
-- url     : https://prove2.me/submissions/5593db24-e1c7-4c7f-987f-5595dc8214b5

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
import Theorems.hex_97.hex_13.Thm_RMT_matrixLargestEigenvalue_of_isHermitian
import Theorems.hex_f4.hex_c3.Thm_Matrix_matrixEntryContinuousLinearMap_apply
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
import Theorems.hex_94.hex_cb.Thm_Matrix_traceRightMulLinearMap_apply
import Theorems.hex_08.hex_89.Thm_Matrix_trace_cfc_eq_spectralTrace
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
theorem _root_.solution {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    Real.exp (matrixLargestEigenvalue hn A) ≤ Matrix.trace (NormedSpace.exp A) := by
  let i0 : Fin (Fintype.card (Fin n)) := ⟨0, by simpa using hn⟩
  have htrace : Matrix.trace (NormedSpace.exp A) = Matrix.spectralTrace hA Real.exp := by
    rw [← CFC.real_exp_eq_normedSpace_exp (a := A)
      (ha := (show IsSelfAdjoint A from hA))]
    exact Matrix.trace_cfc_eq_spectralTrace hA Real.exp
  rw [htrace]
  rw [matrixLargestEigenvalue_of_isHermitian hn hA]
  unfold Matrix.spectralTrace
  exact Finset.single_le_sum (fun _ _ => le_of_lt (Real.exp_pos _)) (Finset.mem_univ i0)
end RMT
