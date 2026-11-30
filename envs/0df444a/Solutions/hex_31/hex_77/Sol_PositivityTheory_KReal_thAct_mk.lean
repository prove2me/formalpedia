-- Prove2me | solution 1 for PositivityTheory.KReal.thAct_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:53:34.489821+00:00
-- url     : https://prove2.me/submissions/2418375c-e9b1-48dc-b519-8d16447dc8d9

import Definitions.hex_fa.hex_27.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_TensorIrr
import Definitions.hex_b5.hex_c9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FockHarmSplit
import Definitions.hex_e9.hex_d8.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FockJointMult
import Definitions.hex_45.hex_35.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FockOneDeg
import Definitions.hex_89.hex_03.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FockWtDeg
import Definitions.hex_39.hex_50.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FockRaiseLow
import Definitions.hex_d0.hex_af.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreDefs
import Theorems.hex_c1.hex_54.Thm_PositivityTheory_KReal_twAct_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real FockH1Action
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.KReal
namespace PositivityTheory.KReal
theorem _root_.solution (p q r s : ℕ) (c τ : ℂ) (W : Mat r s) (f : Pol p q r s) :
    thAct p q r s c τ W (thMkC p q r s c f) = thMkC p q r s c (twAct p q r s τ W f) := by
  change thMkC p q r s c (fockAct2 p q r s W f) + (τ * W.trace) • thMkC p q r s c f = _
  rw [twAct_apply, map_add, map_smul]
end PositivityTheory.KReal
