-- Prove2me | Definitions.hex_4e.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientGermPowerSeriesStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientGermPowerSeriesStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T10:38:35.681439+00:00
-- url     : https://prove2.me/theorems/4ecc4957-6b55-51ca-a7d2-93fc1fb2ff0f
-- title:
--   Abelian Quotient Germ Power Series Statement
-- statement:
--   Definitions and structural lemmas for Abelian Quotient Germ Power Series Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AbelianQuotientGermPowerSeriesStatement.lean

import Mathlib
import Definitions.hex_3e.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientGermPowerSeries
import Definitions.hex_42.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SqMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl Formalism.L2.Pj GlobalTheory.CompanionTheory.Ar.Flat.FrGauge
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


