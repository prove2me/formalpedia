-- Prove2me | Definitions.hex_16.hex_79.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwoPointFibreTwistedResolutionStatement
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_TwoPointFibreTwistedResolutionStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T09:54:44.990135+00:00
-- url     : https://prove2.me/theorems/16797673-eabe-59c6-a96f-b4e29c6af772
-- title:
--   Two Point Fibre Twisted Resolution Statement
-- statement:
--   Definitions and structural lemmas for Two Point Fibre Twisted Resolution Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/TwoPointFibreTwistedResolutionStatement.lean

import Mathlib
import Definitions.hex_19.hex_71.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwoPointFibreTwistedResolution
import Definitions.hex_f9.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsFibreChartIff
import Definitions.hex_33.hex_33.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAnalyticOrbitOffBoundaryStatement
import Definitions.hex_25.hex_25.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwoByTwoMinorGramIdentityStatement
import Definitions.hex_5f.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ElementaryFactorPropertiesStatement
import Definitions.hex_02.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogNormProductFormulaStatement
import Definitions.hex_46.hex_de.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogSineFormulaStatement
import Definitions.hex_4a.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_StepFactorNeZeroStatement
import Definitions.hex_7a.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UnipotentValueNeZeroStatement
import Definitions.hex_df.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ValueConstantOnOrbitStatement
import Definitions.hex_ba.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwoPointFibreChartSecondStatement
import Definitions.hex_1c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RealisationBijectiveDegreeOneStatement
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
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Fib


