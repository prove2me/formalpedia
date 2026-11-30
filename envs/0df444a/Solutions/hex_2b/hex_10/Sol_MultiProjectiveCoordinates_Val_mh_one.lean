-- Prove2me | solution 1 for MultiProjectiveCoordinates.Val.mh_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:02:21.689042+00:00
-- url     : https://prove2.me/submissions/f820f220-2620-4bcd-b503-1a1a174483ba

import Mathlib
import Definitions.hex_6f.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplier
import Definitions.hex_24.hex_91.Def_Development_WeilBound_CoreStatements_RationalSupMetrics_AevalCoordProd
import Theorems.hex_60.hex_c6.Thm_MultiProjectiveCoordinates_Val_mh_C

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
open MultiProjectiveCoordinates MultiProjectiveCoordinates.Val
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Small
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace MultiProjectiveCoordinates.Val
theorem _root_.solution : IsMultiHomog (1 : MRing ι) 0 := by
  have := mh_C (ι := ι) 1
  rwa [map_one] at this
end MultiProjectiveCoordinates.Val
