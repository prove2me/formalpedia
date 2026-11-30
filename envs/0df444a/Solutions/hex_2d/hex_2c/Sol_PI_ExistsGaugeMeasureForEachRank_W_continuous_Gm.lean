-- Prove2me | solution 1 for PI.ExistsGaugeMeasureForEachRank.W.continuous_Gm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T08:29:14.749788+00:00
-- url     : https://prove2.me/submissions/79a9e4b2-f28c-4f56-b645-252f5796f247

import Mathlib
import Definitions.hex_97.hex_76.Def_Formalism_PeriodIntegrals_ExistsGaugeMeasureForEachRank
import Definitions.hex_21.hex_b2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CircleGaugeAction_DglApplyOff
import Definitions.hex_11.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CircleGaugeAction_OfRealCoordsSmulCenterCoord
import Definitions.hex_dc.hex_08.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CircleGaugeAction_ContinuousLmulM
import Theorems.hex_30.hex_8f.Thm_PI_ExistsGaugeMeasureForEachRank_W_dgl_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Topology Set Real
open scoped ENNReal
open PI PI.ExistsGaugeMeasureForEachRank PI.ExistsGaugeMeasureForEachRank.W
variable {r : ℕ}
namespace PI.ExistsGaugeMeasureForEachRank.W
theorem _root_.solution : Continuous (Gm r) := by
  have hc : Continuous fun θ : AddCircle (2 * π) => ((AddCircle.toCircle θ : Circle) : ℂ) :=
    continuous_subtype_val.comp AddCircle.continuous_toCircle
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [Gm, dgl_apply]
  split_ifs
  · exact hc
  · exact continuous_const
  · exact continuous_const
end PI.ExistsGaugeMeasureForEachRank.W
