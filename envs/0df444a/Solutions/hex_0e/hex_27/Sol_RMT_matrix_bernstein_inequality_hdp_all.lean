-- Prove2me | solution 1 for RMT.matrix_bernstein_inequality_hdp_all
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:29:17.718187+00:00
-- url     : https://prove2.me/submissions/12f1ae1b-5c55-41a1-9909-c6695d0e4b01

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
import Theorems.hex_d0.hex_04.Thm_RMT_matrixBernsteinVarianceProxy_nonneg
import Theorems.hex_81.hex_cc.Thm_RMT_matrixBernstein_norm_tail_le_of_pos_variance
import Theorems.hex_98.hex_a9.Thm_RMT_matrixBernstein_norm_tail_le_of_zero_variance
import Theorems.hex_b0.hex_d5.Thm_RMT_matrix_bernstein_inequality_hdp_of_no_summands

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
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (K : ℝ) :
    matrix_bernstein_inequality_hdp X μ K := by
  cases N with
  | zero =>
      exact matrix_bernstein_inequality_hdp_of_no_summands X μ K
  | succ N =>
      intro hn hindep h_integrable h_square_integrable h_mean_zero h_symmetric
        h_norm_bound t ht
      by_cases hσpos : 0 < matrixBernsteinVarianceProxy μ X
      · exact matrixBernstein_norm_tail_le_of_pos_variance
          (N := N + 1) hn (Nat.succ_pos N) X μ hindep hσpos ht h_integrable
          h_square_integrable h_mean_zero h_symmetric h_norm_bound
      · have hσzero : matrixBernsteinVarianceProxy μ X = 0 := by
          exact le_antisymm (le_of_not_gt hσpos) (matrixBernsteinVarianceProxy_nonneg μ X)
        exact matrixBernstein_norm_tail_le_of_zero_variance
          hn X μ hσzero ht h_square_integrable h_symmetric
end RMT
