-- Prove2me | solution 1 for P2M_LeastSquares_linear___star_eq_790814b8232d
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:34:41.153151+00:00
-- url     : https://prove2.me/submissions/6e33704e-e681-4508-84ff-b9f7a907cd00

import Definitions.hex_8f.hex_60.Def_SLT_LeastSquares_MasterErrorBound
import Definitions.hex_fa.hex_44.Def_SLT_LeastSquares_LinearRegression_GaussianComplexity
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Definitions.hex_ee.hex_2e.Def_SLT_LeastSquares_LinearRegression_MinimaxRate

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution (σ : ℝ) (d n : ℕ) :
    linear_δ_star σ d n = 192 * Real.sqrt 2 * σ * Real.sqrt d / Real.sqrt n := by
  unfold linear_δ_star linear_C1
  ring
end LeastSquares
