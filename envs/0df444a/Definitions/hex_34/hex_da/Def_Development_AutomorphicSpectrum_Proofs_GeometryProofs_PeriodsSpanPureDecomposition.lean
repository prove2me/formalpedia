-- Prove2me | Definitions.hex_34.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodsSpanPureDecomposition
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodsSpanPureDecomposition
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T09:48:52.547657+00:00
-- url     : https://prove2.me/theorems/34dab65a-29a5-5853-8d62-3e06b8787fe6
-- title:
--   Periods Span Pure Decomposition
-- statement:
--   Definitions and structural lemmas for Periods Span Pure Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PeriodsSpanPureDecomposition.lean

import Mathlib
import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_e3.hex_66.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GPureSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
namespace GlobalTheory.CompanionTheory.Ar.Fl
end GlobalTheory.CompanionTheory.Ar.Fl


