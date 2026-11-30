-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Loj.analyticAt_dirDeriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:40:36.751908+00:00
-- url     : https://prove2.me/submissions/7c2b57dc-bb9d-4ee4-9967-8409a0090a43

import Mathlib
import Definitions.hex_fc.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LojasiewiczInequalityAnalytic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Loj
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace GlobalTheory.CompanionTheory.Loj
theorem _root_.solution (v : E) {h : E → ℂ} {y : E} (hh : AnalyticAt ℂ h y) :
    AnalyticAt ℂ (dirDeriv v h) y :=
  ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp hh.fderiv
end GlobalTheory.CompanionTheory.Loj
