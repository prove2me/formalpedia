-- Prove2me | Definitions.hex_6c.hex_da.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalRegularizationGradientBound
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalRegularizationGradientBound
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T08:31:02.557532+00:00
-- url     : https://prove2.me/theorems/6cdaa447-320e-596d-9934-7c9bfc7d4020
-- title:
--   Local Regularization Gradient Bound
-- statement:
--   Definitions and structural lemmas for Local Regularization Gradient Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LocalRegularizationGradientBound.lean

import Mathlib
import Definitions.hex_d6.hex_3c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegGlue
import Definitions.hex_4a.hex_b9.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartC
import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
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
namespace GlobalTheory.CompanionTheory.Ar.Giv
end GlobalTheory.CompanionTheory.Ar.Giv


