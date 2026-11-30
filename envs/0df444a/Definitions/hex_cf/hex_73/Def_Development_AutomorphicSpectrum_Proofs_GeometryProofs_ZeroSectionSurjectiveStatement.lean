-- Prove2me | Definitions.hex_cf.hex_73.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ZeroSectionSurjectiveStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_ZeroSectionSurjectiveStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T10:16:06.038219+00:00
-- url     : https://prove2.me/theorems/cf732815-eb4f-5b7a-a092-3e295507364f
-- title:
--   Zero Section Surjective Statement
-- statement:
--   Definitions and structural lemmas for Zero Section Surjective Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ZeroSectionSurjectiveStatement.lean

import Mathlib
import Definitions.hex_12.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ZeroSectionSurjective
import Definitions.hex_59.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TranslDiffEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Coc
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


