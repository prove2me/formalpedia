-- Prove2me | solution 1 for MultiProjectiveCoordinates.Val.mhb_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:55:20.588616+00:00
-- url     : https://prove2.me/submissions/5b755f87-da01-4bae-a843-60aa512057ce

import Mathlib
import Definitions.hex_4e.hex_2c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_SectionInputs
import Definitions.hex_60.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PConeTrdeg
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
import Definitions.hex_30.hex_54.Def_Development_WeilBound_CoreStatements_RationalSupMetrics_MhbNeg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MultiProjectiveCoordinates MultiProjectiveCoordinates.Val
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights GlobalTheory.CompanionTheory.Ar.Small
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
omit [Fintype K]
namespace MultiProjectiveCoordinates.Val
theorem _root_.solution {g h : MRing ι} {a : K → ℕ} (hg : IsMultiHomog g a) (hh : IsMultiHomog h a) :
    IsMultiHomog (g + h) a := by
  classical
  intro m hm
  rcases Finset.mem_union.1 (support_add hm) with h1 | h1
  exacts [hg m h1, hh m h1]
end MultiProjectiveCoordinates.Val
