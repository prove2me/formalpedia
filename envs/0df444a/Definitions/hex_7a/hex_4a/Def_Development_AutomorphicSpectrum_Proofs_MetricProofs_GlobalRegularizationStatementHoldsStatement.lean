-- Prove2me | Definitions.hex_7a.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GlobalRegularizationStatementHoldsStatement
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_GlobalRegularizationStatementHoldsStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T09:10:50.754162+00:00
-- url     : https://prove2.me/theorems/7a4a6a06-9a6f-510c-8fd8-8f9c1bcb922e
-- title:
--   Global Regularization Statement Holds Statement
-- statement:
--   Definitions and structural lemmas for Global Regularization Statement Holds Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/GlobalRegularizationStatementHoldsStatement.lean

import Mathlib
import Definitions.hex_7c.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GlobalRegularizationStatementHolds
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


