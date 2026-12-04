-- Prove2me | Definitions.hex_8c.hex_07.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FamilyPurePeriodsSpan
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_FamilyPurePeriodsSpan
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T02:05:23.847263+00:00
-- url     : https://prove2.me/theorems/8c075038-dc92-5cd5-9dfe-77077600f34c
-- title:
--   Family Pure Periods Span
-- statement:
--   Definitions and structural lemmas for Family Pure Periods Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FamilyPurePeriodsSpan.lean

import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_c1.hex_f2.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GRational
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
namespace GlobalTheory.CompanionTheory.Ggeo
end GlobalTheory.CompanionTheory.Ggeo


