-- Prove2me | Definitions.hex_bf.hex_21.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsContinuousOrbitSectionStatement
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsContinuousOrbitSectionStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T09:12:37.792136+00:00
-- url     : https://prove2.me/theorems/bf218bdf-6ef8-51a9-a5c9-2bf1ec3a3027
-- title:
--   Exists Continuous Orbit Section Statement
-- statement:
--   Definitions and structural lemmas for Exists Continuous Orbit Section Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsContinuousOrbitSectionStatement.lean

import Mathlib
import Definitions.hex_6f.hex_05.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsContinuousOrbitSection
import Definitions.hex_35.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsBaseChart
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


