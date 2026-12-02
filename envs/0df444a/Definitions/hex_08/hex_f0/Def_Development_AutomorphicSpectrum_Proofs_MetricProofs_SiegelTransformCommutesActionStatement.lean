-- Prove2me | Definitions.hex_08.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SiegelTransformCommutesActionStatement
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_SiegelTransformCommutesActionStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-02T17:30:46.201681+00:00
-- url     : https://prove2.me/theorems/08f0b4aa-7d1f-5051-9aa1-b3fa456bb332
-- title:
--   Siegel Transform Commutes Action Statement
-- statement:
--   Definitions and structural lemmas for Siegel Transform Commutes Action Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SiegelTransformCommutesActionStatement.lean

import Mathlib
import Definitions.hex_d4.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SiegelTransformCommutesAction
import Definitions.hex_48.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BigZe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace
open scoped ComplexOrder
open GlobalTheory.CompanionTheory.Ar.Cusp.Univ


