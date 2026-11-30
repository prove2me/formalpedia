-- Prove2me | solution 1 for RMT.matrixBernsteinMgfRate_den_optimizingLambda_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:03:34.201504+00:00
-- url     : https://prove2.me/submissions/0551c874-b5a4-40a4-b3ca-129e2ccfa46c

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
import Theorems.hex_33.hex_73.Thm_RMT_matrixBernsteinMgfRate_den_optimizingLambda_eq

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
    0 < 1 - |matrixBernsteinOptimizingLambda σ_sq K t| * K / 3 := by
  rw [matrixBernsteinMgfRate_den_optimizingLambda_eq hσ hK ht]
  have hd_pos : 0 < σ_sq + K * t / 3 := by
    exact add_pos_of_pos_of_nonneg hσ (div_nonneg (mul_nonneg hK ht) (by norm_num))
  exact div_pos hσ hd_pos
end RMT
