-- Prove2me | Definitions.hex_79.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ScaledCoordinatesValueAtPointStatement
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_ScaledCoordinatesValueAtPointStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T09:49:01.477149+00:00
-- url     : https://prove2.me/theorems/79fafdbb-ea4f-5b93-9a83-55d9141d7dfe
-- title:
--   Scaled Coordinates Value At Point Statement
-- statement:
--   Definitions and structural lemmas for Scaled Coordinates Value At Point Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ScaledCoordinatesValueAtPointStatement.lean

import Mathlib
import Definitions.hex_77.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ScaledCoordinatesValueAtPoint
import Definitions.hex_f7.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TransPtBase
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
open GlobalTheory.CompanionTheory.Ar.PB.CovGraph


