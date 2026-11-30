-- Prove2me | solution 1 for P2M_LeastSquares_linear___star_rank_pos_063bd96effd0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:09:31.008814+00:00
-- url     : https://prove2.me/submissions/c0371e6f-eccd-4a3e-8ab3-ccae36217c50

import Definitions.hex_8f.hex_60.Def_SLT_LeastSquares_MasterErrorBound
import Definitions.hex_fa.hex_44.Def_SLT_LeastSquares_LinearRegression_GaussianComplexity
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Definitions.hex_ee.hex_2e.Def_SLT_LeastSquares_LinearRegression_MinimaxRate

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution {σ : ℝ} (hσ : 0 < σ) {r : ℕ} (hr : 0 < r) (hn : 0 < n) :
    0 < linear_δ_star_rank σ r n := by
  unfold linear_δ_star_rank linear_C1
  positivity
end LeastSquares
