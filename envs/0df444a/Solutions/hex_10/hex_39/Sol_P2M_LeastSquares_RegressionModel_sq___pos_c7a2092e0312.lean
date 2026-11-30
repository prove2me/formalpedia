-- Prove2me | solution 1 for P2M_LeastSquares_RegressionModel_sq___pos_c7a2092e0312
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:18:50.735626+00:00
-- url     : https://prove2.me/submissions/21440d7a-232b-4fe2-900c-14ba67573da1

import Mathlib
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {X : Type*}
variable {n : ℕ}
namespace LeastSquares
namespace RegressionModel
theorem _root_.solution (M : RegressionModel n X) : 0 < M.σ ^ 2 :=
  sq_pos_of_pos M.hσ_pos
end RegressionModel
end LeastSquares
