-- Prove2me | solution 1 for RMT.matrixBernsteinMgfRate_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:38:40.922177+00:00
-- url     : https://prove2.me/submissions/341aea78-f083-4031-b1da-c4e43a60a372

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_71
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_72
namespace RMT
theorem _root_.solution {K l : ℝ}
    (hden : 0 ≤ 1 - |l| * K / 3) :
    0 ≤ matrixBernsteinMgfRate K l := by
  exact div_nonneg (div_nonneg (sq_nonneg l) (by norm_num)) hden
end RMT
