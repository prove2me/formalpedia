-- Prove2me | solution 1 for P2M_Formalism_MainNotions_S_Pv_Mom_quotRightInv__0774ba4c8c97
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:14:09.773307+00:00
-- url     : https://prove2.me/submissions/42e0ad6c-34f1-4969-9480-b00c7c3319c9

import Definitions.hex_ce.hex_f1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MomMain
import Definitions.hex_54.hex_76.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QuotSetU
import Definitions.hex_b7.hex_3c.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QuotInv
import Definitions.hex_9f.hex_ed.Def_Formalism_PeriodIntegrals_QuotSetU
import Definitions.hex_d2.hex_0d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MomFinal
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.Mom
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Bridge
namespace Formalism.MainNotions.S.Pv.Mom
theorem _root_.solution (hI : PI.QuotInv) (hU : PI.QuotSetU) : Formalism.MainNotions.LowestKTypeMultiplicity.QuotRightInv := by
  intro k r z μG μS νq hz hT hG hS hq κ hκ F hF hFS
  obtain ⟨h1, h2, h3, h4, h5⟩ := hU k r z hz hT
  exact hI (2 * r + k + 1) _ _ μG μS νq ⟨h1, h2, h3, hG, hS, h4 μG hG, h5 μS hS, hq⟩ F hF hFS κ hκ
end Formalism.MainNotions.S.Pv.Mom
