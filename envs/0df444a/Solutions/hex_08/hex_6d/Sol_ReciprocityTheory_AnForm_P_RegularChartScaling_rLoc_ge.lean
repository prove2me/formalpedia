-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.RegularChartScaling.rLoc_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:08:05.373187+00:00
-- url     : https://prove2.me/submissions/e4271559-35e5-4734-b791-c05c6ff030ad

import Definitions.hex_3e.hex_6c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartA
import Definitions.hex_2c.hex_94.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartB
import Theorems.hex_5d.hex_44.Thm_ReciprocityTheory_AnForm_P_RegularChartScaling_log_term_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.P.RegularChartScaling
open MeasureTheory Metric Filter Topology Set
open ReciprocityTheory.AnForm.A
noncomputable section
variable {D : ℕ}
namespace ReciprocityTheory.AnForm.P.RegularChartScaling
theorem _root_.solution (S : Finset (Fin D)) (m : Fin D → ℕ) {x : Fin D → ℂ} (hx : ∀ i, ‖x i‖ ≤ 2) :
    Real.exp 1 ≤ rLoc S m x := by
  unfold rLoc
  have : 0 ≤ ∑ i ∈ S, (m i : ℝ) * Real.log (4 / ‖x i‖ ^ 2) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (log_term_nonneg (hx i))
  linarith
end ReciprocityTheory.AnForm.P.RegularChartScaling
