-- Prove2me | solution 1 for O3.belowRegularizedMinimizer_budget
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:10:58.26855+00:00
-- url     : https://prove2.me/submissions/21b8cdf4-e809-452a-9344-19169253571d

import Definitions.hex_06.hex_23.Def_O3_BelowTwo
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_1d.hex_1f.Def_O3_Stage4AlgebraRadius
import Theorems.hex_25.hex_ea.Thm_O3_belowRegularizedMinimizer_radius
import Theorems.hex_9a.hex_a9.Thm_O3_minimizerDistance_nonneg_of_nonempty
import Theorems.hex_0e.hex_c1.Thm_O3_belowRegularizer_le_radius_budget

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {d : ℕ} {p lambda sigma D : ℝ}
    (hlambda : 0 < lambda) (hsigma : 0 < sigma)
    {f : Point d → ℝ} {x0 xlambda : Point d}
    (hmin_nonempty : (MinimizerSet f).Nonempty)
    (hxlambda : ∀ z, belowPhi p lambda f x0 xlambda ≤
      belowPhi p lambda f x0 z)
    (hDR : minimizerDistance p f x0 ≤ D) :
    (1 / sigma) * quadraticRegularizer p x0 xlambda ≤
      D ^ 2 / (2 * sigma) := by
  apply belowRegularizer_le_radius_budget hsigma
    (minimizerDistance_nonneg_of_nonempty hmin_nonempty) hDR
  exact belowRegularizedMinimizer_radius hlambda hmin_nonempty hxlambda
end O3
