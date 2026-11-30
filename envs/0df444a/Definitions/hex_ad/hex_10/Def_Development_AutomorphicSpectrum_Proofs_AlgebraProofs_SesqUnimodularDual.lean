-- Prove2me | Definitions.hex_ad.hex_10.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SesqUnimodularDual
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SesqUnimodularDual
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T09:54:11.87426+00:00
-- url     : https://prove2.me/theorems/ad1077ed-d61f-5d1b-8adf-7a106622cdfa
-- title:
--   Sesq Unimodular Dual
-- statement:
--   Definitions and structural lemmas for Sesq Unimodular Dual, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/SesqUnimodularDual.lean

import Mathlib
import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_14.hex_5c.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_TraceIntegralOfCodifferent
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


