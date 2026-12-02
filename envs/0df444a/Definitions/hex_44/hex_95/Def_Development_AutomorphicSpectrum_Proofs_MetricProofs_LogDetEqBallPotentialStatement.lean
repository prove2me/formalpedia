-- Prove2me | Definitions.hex_44.hex_95.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogDetEqBallPotentialStatement
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_LogDetEqBallPotentialStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-02T17:29:33.966194+00:00
-- url     : https://prove2.me/theorems/4495c32c-d5b8-53a4-9d1d-8198bfe7fa9b
-- title:
--   Log Det Eq Ball Potential Statement
-- statement:
--   Definitions and structural lemmas for Log Det Eq Ball Potential Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LogDetEqBallPotentialStatement.lean

import Mathlib
import Definitions.hex_e8.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogDetEqBallPotential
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


