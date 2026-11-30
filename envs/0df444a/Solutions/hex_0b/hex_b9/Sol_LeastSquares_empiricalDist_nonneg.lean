-- Prove2me | solution 1 for LeastSquares.empiricalDist_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:19:25.68726+00:00
-- url     : https://prove2.me/submissions/e1f4fdfb-269c-4c9c-ba75-a48f084e48be

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
import Definitions.hex_cb.hex_11.Def_SLT_Dudley
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Theorems.hex_b2.hex_be.Thm_LeastSquares_empiricalNorm_nonneg


set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric GaussianMeasure
open LeastSquares
variable {X : Type*}
namespace LeastSquares
theorem _root_.solution (n : ℕ) (x : Fin n → X) (g₁ g₂ : X → ℝ) :
    0 ≤ empiricalDist n x g₁ g₂ :=
  empiricalNorm_nonneg n _
end LeastSquares
