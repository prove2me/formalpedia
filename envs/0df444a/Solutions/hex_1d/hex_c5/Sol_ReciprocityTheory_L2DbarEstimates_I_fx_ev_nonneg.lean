-- Prove2me | solution 1 for ReciprocityTheory.L2DbarEstimates.I.fx_ev_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:32:58.925909+00:00
-- url     : https://prove2.me/submissions/efbb1593-2b29-447b-9602-52e293c3f37c

import Definitions.hex_8d.hex_00.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_FixedB
import Definitions.hex_fa.hex_0c.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_FixedC
import Definitions.hex_0d.hex_30.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_FxExpNegWgtLeShell

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.I
open MeasureTheory Metric Filter Topology Set
open scoped ENNReal ContDiff
noncomputable section
namespace ReciprocityTheory.L2DbarEstimates.I
theorem _root_.solution {M : Type*} (n : ℕ) (g : Fin n → M → ℂ) (ph : M → ℝ) (r : ℝ) (x : M) :
    0 ≤ ev n g ph r x := by
  unfold ev; positivity
end ReciprocityTheory.L2DbarEstimates.I
