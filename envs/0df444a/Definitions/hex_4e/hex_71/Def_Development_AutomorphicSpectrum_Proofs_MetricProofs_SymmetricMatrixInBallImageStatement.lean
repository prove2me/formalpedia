-- Prove2me | Definitions.hex_4e.hex_71.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SymmetricMatrixInBallImageStatement
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_SymmetricMatrixInBallImageStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-02T17:29:34.979101+00:00
-- url     : https://prove2.me/theorems/4e712170-3ffa-5a51-82ad-9028a2e16b30
-- title:
--   Symmetric Matrix In Ball Image Statement
-- statement:
--   Definitions and structural lemmas for Symmetric Matrix In Ball Image Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SymmetricMatrixInBallImageStatement.lean

import Mathlib
import Definitions.hex_bf.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SymmetricMatrixInBallImage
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


