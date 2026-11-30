-- Prove2me | Definitions.hex_ac.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LeviNonnegInChartOfPshStatement
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_LeviNonnegInChartOfPshStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T08:40:47.032112+00:00
-- url     : https://prove2.me/theorems/ac7bdd7f-f335-5235-87df-1dcf41e11aa2
-- title:
--   Levi Nonneg In Chart Of Psh Statement
-- statement:
--   Definitions and structural lemmas for Levi Nonneg In Chart Of Psh Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LeviNonnegInChartOfPshStatement.lean

import Mathlib
import Definitions.hex_12.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LeviNonnegInChartOfPsh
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


