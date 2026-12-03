-- Prove2me | Definitions.hex_97.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LUTwistRefactorizationStatement
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_LUTwistRefactorizationStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T23:46:38.784484+00:00
-- url     : https://prove2.me/theorems/973b7583-6db6-593a-a9f1-66a3540d370a
-- title:
--   LUTwist Refactorization Statement
-- statement:
--   Definitions and structural lemmas for LUTwist Refactorization Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LUTwistRefactorizationStatement.lean

import Mathlib
import Definitions.hex_43.hex_72.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LUTwistRefactorization
import Definitions.hex_35.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsBaseChart
import Definitions.hex_50.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogPeriodStatement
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
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WMan


