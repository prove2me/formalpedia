-- Prove2me | Definitions.hex_2a.hex_05.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizationGlueBounds
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizationGlueBounds
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T08:33:36.435229+00:00
-- url     : https://prove2.me/theorems/2a051daa-0306-56cc-9bc8-5a28d9d5fb48
-- title:
--   Regularization Glue Bounds
-- statement:
--   Definitions and structural lemmas for Regularization Glue Bounds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RegularizationGlueBounds.lean

import Mathlib
import Definitions.hex_d6.hex_3c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegGlue
import Definitions.hex_4a.hex_b9.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartC
import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_09.hex_53.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LoglogQuotNonneg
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
namespace GlobalTheory.CompanionTheory.Ar.RegFin
end GlobalTheory.CompanionTheory.Ar.RegFin


