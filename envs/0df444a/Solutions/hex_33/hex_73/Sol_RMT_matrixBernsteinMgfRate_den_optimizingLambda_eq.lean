-- Prove2me | solution 1 for RMT.matrixBernsteinMgfRate_den_optimizingLambda_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:02:57.266157+00:00
-- url     : https://prove2.me/submissions/fb30f622-cecb-447e-a687-f85cb43402d9

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
import Theorems.hex_94.hex_e0.Thm_RMT_matrixBernsteinOptimizingLambda_nonneg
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
omit [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution
    {σ_sq K t : ℝ} (hσ : 0 < σ_sq) (hK : 0 ≤ K) (ht : 0 ≤ t) :
    1 - |matrixBernsteinOptimizingLambda σ_sq K t| * K / 3 =
      σ_sq / (σ_sq + K * t / 3) := by
  have hd_pos : 0 < σ_sq + K * t / 3 := by
    exact add_pos_of_pos_of_nonneg hσ (div_nonneg (mul_nonneg hK ht) (by norm_num))
  have hl_nonneg : 0 ≤ matrixBernsteinOptimizingLambda σ_sq K t :=
    matrixBernsteinOptimizingLambda_nonneg hσ.le hK ht
  rw [abs_of_nonneg hl_nonneg]
  simp [matrixBernsteinOptimizingLambda]
  field_simp [hd_pos.ne']
  ring
end RMT
