-- Prove2me | Definitions.hex_04.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LowerUnipotentFamilyAnalyticStatement
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_LowerUnipotentFamilyAnalyticStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T09:12:39.961498+00:00
-- url     : https://prove2.me/theorems/04e25f73-2bca-5d48-a664-92151291917a
-- title:
--   Lower Unipotent Family Analytic Statement
-- statement:
--   Definitions and structural lemmas for Lower Unipotent Family Analytic Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LowerUnipotentFamilyAnalyticStatement.lean

import Mathlib
import Definitions.hex_0f.hex_56.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LowerUnipotentFamilyAnalytic
import Definitions.hex_cb.hex_60.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BasePartFlagPt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq


