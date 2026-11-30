-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.oc_rLoc_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:58:41.387154+00:00
-- url     : https://prove2.me/submissions/6a4ffdbb-9ab0-42cc-a755-5ed89f50d75a

import Mathlib
import Definitions.hex_d6.hex_3c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegGlue
import Definitions.hex_4a.hex_b9.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartC
import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_a1.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalPshRegularizationLogBoundStatement
import Definitions.hex_58.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalRegularizationGradientBoundStatement
import Definitions.hex_51.hex_83.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MollifyConvergesC2Rate
import Definitions.hex_77.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalLeviPshRegularization

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
variable {D : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution (S : Finset (Fin D)) (m : Fin D → ℕ) :
    ContinuousOn (rLoc S m) (ReciprocityTheory.AnForm.A.coordDiv S)ᶜ := by
  unfold rLoc
  refine continuousOn_const.add (continuousOn_finset_sum _ fun i hi => ?_)
  refine continuousOn_const.mul (ContinuousOn.log ?_ ?_)
  · refine continuousOn_const.div (by fun_prop) ?_
    intro z hz
    have : z i ≠ 0 := fun h0 => hz ⟨i, hi, h0⟩
    positivity
  · intro z hz
    have : z i ≠ 0 := fun h0 => hz ⟨i, hi, h0⟩
    positivity
end GlobalTheory.CompanionTheory.Ar.Giv
