-- Prove2me | Definitions.hex_f2.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentPluckerOrbitStatement
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentPluckerOrbitStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T09:11:30.473245+00:00
-- url     : https://prove2.me/theorems/f2a16a2f-1594-537c-8de3-68034025ce00
-- title:
--   Flag Adjacent Plucker Orbit Statement
-- statement:
--   Definitions and structural lemmas for Flag Adjacent Plucker Orbit Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagAdjacentPluckerOrbitStatement.lean

import Mathlib
import Definitions.hex_05.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentPluckerOrbit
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


