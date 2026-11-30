-- Prove2me | Definitions.hex_ef.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalDensityInclusionExclusionStatement
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalDensityInclusionExclusionStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T09:03:52.036977+00:00
-- url     : https://prove2.me/theorems/ef9ec0be-5207-53a7-afec-533c155629f5
-- title:
--   Local Density Inclusion Exclusion Statement
-- statement:
--   Definitions and structural lemmas for Local Density Inclusion Exclusion Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LocalDensityInclusionExclusionStatement.lean

import Mathlib
import Definitions.hex_67.hex_78.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalDensityInclusionExclusion
import Mathlib
import Definitions.hex_fb.hex_a6.Def_ReciprocityTheory_AnalyticForms_LeviForms_ConvExpandStatement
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


