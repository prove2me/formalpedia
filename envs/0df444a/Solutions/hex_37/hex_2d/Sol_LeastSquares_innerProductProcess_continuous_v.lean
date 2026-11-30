-- Prove2me | solution 1 for LeastSquares.innerProductProcess_continuous_v
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:16:49.449779+00:00
-- url     : https://prove2.me/submissions/d3e1b9f1-e0ab-410d-aac7-a13a7072f677

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
import Definitions.hex_cb.hex_11.Def_SLT_Dudley
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Theorems.hex_6c.hex_b4.Thm_LeastSquares_EmpiricalSpace_continuous_coord

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric GaussianMeasure
open LeastSquares
variable {X : Type*}
namespace LeastSquares
theorem _root_.solution (n : ℕ) (w : Fin n → ℝ) :
    Continuous (fun v : EmpiricalSpace n => innerProductProcess n v w) := by
  unfold innerProductProcess
  refine Continuous.mul continuous_const ?_
  refine continuous_finsetSum _ (fun i _ => ?_)
  exact Continuous.mul continuous_const (EmpiricalSpace.continuous_coord n i)
end LeastSquares
