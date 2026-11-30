-- Prove2me | solution 1 for RMT.matrixBernstein_upperTail_trace_exp_dominates_ae_of_sum_isHermitian_ae
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:05:23.009884+00:00
-- url     : https://prove2.me/submissions/5d44f677-8086-4818-a6eb-fb5286db2859

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
import Theorems.hex_ea.hex_54.Thm_RMT_exp_mul_le_trace_exp_smul_of_largestEigenvalue_ge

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
    {μ : Measure Ω} (hn : 0 < n) {X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    (hXsum : ∀ᵐ ω ∂μ, (matrixBernsteinSum X ω).IsHermitian)
    {l t : ℝ} (hl : 0 ≤ l) :
    ∀ᵐ ω ∂μ,
      ω ∈ matrixBernsteinUpperTailEvent hn X t →
        Real.exp (l * t) ≤
          Matrix.trace (NormedSpace.exp (l • matrixBernsteinSum X ω)) := by
  filter_upwards [hXsum] with ω hω htail
  exact exp_mul_le_trace_exp_smul_of_largestEigenvalue_ge hn hω hl htail
end RMT
