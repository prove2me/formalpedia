-- Prove2me | Definitions.hex_d7.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LowerUnipotentOrbitEqualityStatement
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_LowerUnipotentOrbitEqualityStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T11:27:12.00172+00:00
-- url     : https://prove2.me/theorems/d7c4f2b8-dcdc-5d08-ba71-2ead874d4931
-- title:
--   Lower Unipotent Orbit Equality Statement
-- statement:
--   Definitions and structural lemmas for Lower Unipotent Orbit Equality Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LowerUnipotentOrbitEqualityStatement.lean

import Mathlib
import Definitions.hex_0d.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LowerUnipotentOrbitEquality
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


