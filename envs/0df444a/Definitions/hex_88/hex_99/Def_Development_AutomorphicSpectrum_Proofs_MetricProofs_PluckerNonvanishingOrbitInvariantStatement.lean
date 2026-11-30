-- Prove2me | Definitions.hex_88.hex_99.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PluckerNonvanishingOrbitInvariantStatement
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_PluckerNonvanishingOrbitInvariantStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T09:15:22.664242+00:00
-- url     : https://prove2.me/theorems/8899325a-a510-4493-b991-5a040ef73568
-- title:
--   Plucker Nonvanishing Orbit Invariant Statement
-- statement:
--   Definitions and structural lemmas for Plucker Nonvanishing Orbit Invariant Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/PluckerNonvanishingOrbitInvariantStatement.lean

import Mathlib
import Definitions.hex_ef.hex_28.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PluckerNonvanishingOrbitInvariant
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


