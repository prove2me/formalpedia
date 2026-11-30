-- Prove2me | Definitions.hex_35.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_StepRowsInverseNonzeroEntry
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_StepRowsInverseNonzeroEntry
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T09:00:51.61816+00:00
-- url     : https://prove2.me/theorems/356c4520-4c75-54c4-8ba6-123a56f3cf5b
-- title:
--   Step Rows Inverse Nonzero Entry
-- statement:
--   Definitions and structural lemmas for Step Rows Inverse Nonzero Entry, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/StepRowsInverseNonzeroEntry.lean

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_b5.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishingStatement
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
namespace GlobalTheory.CompanionTheory.Ar.PB.UnitComb
end GlobalTheory.CompanionTheory.Ar.PB.UnitComb


