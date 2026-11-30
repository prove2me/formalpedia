-- Prove2me | Definitions.hex_32.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalLeviPshRegularizationStatement
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalLeviPshRegularizationStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T08:54:55.463925+00:00
-- url     : https://prove2.me/theorems/32ee02be-bd8a-5e42-af3e-4d5af067c81f
-- title:
--   Local Levi Psh Regularization Statement
-- statement:
--   Definitions and structural lemmas for Local Levi Psh Regularization Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LocalLeviPshRegularizationStatement.lean

import Mathlib
import Definitions.hex_77.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalLeviPshRegularization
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


