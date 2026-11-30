-- Prove2me | Definitions.hex_d6.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatGenFrameIndependent
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatGenFrameIndependent
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T10:40:17.021974+00:00
-- url     : https://prove2.me/theorems/d6fc9d08-a1b4-4e9f-b6db-a5a66b2a0536
-- title:
--   Flat Gen Frame Independent
-- statement:
--   Definitions and structural lemmas for Flat Gen Frame Independent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlatGenFrameIndependent.lean

import Mathlib
import Definitions.hex_11.hex_21.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsConstMul
import Definitions.hex_c2.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PeriodHermitianTypeCompatibilityStatement
import Definitions.hex_93.hex_69.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodEigenFrameStatement
import Definitions.hex_7c.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HermitianPeriodLinearAlgebraStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
namespace GlobalTheory.CompanionTheory.Ar.Flat.Ratio
open Matrix
local notation "HF" => ReciprocityTheory.ChartRestriction.G.Geo.Tor.hermForm
end GlobalTheory.CompanionTheory.Ar.Flat.Ratio
namespace GlobalTheory.CompanionTheory.Ar.Flat.Ratio
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
end GlobalTheory.CompanionTheory.Ar.Flat.Ratio


