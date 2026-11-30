-- Prove2me | solution 1 for RMT.matrixBernstein_trace_exp_nonneg_ae_of_summands_isHermitian_ae
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:04:21.492092+00:00
-- url     : https://prove2.me/submissions/1ce2492a-c602-4b3c-9d38-49f9e82edebc

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
import Theorems.hex_1a.hex_be.Thm_RMT_matrixBernstein_trace_exp_nonneg_ae_of_sum_isHermitian_ae
import Theorems.hex_43.hex_02.Thm_RMT_matrixBernsteinSum_isHermitian_ae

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
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian) (l : ℝ) :
    0 ≤ᵐ[μ] fun ω =>
      Matrix.trace (NormedSpace.exp (l • matrixBernsteinSum X ω)) :=
  matrixBernstein_trace_exp_nonneg_ae_of_sum_isHermitian_ae
    (matrixBernsteinSum_isHermitian_ae (X := X) (μ := μ) hX_symmetric) l
end RMT
