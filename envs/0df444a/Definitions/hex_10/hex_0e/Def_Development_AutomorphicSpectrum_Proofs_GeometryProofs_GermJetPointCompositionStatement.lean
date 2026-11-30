-- Prove2me | Definitions.hex_10.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermJetPointCompositionStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermJetPointCompositionStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T10:26:04.411274+00:00
-- url     : https://prove2.me/theorems/100e313c-cf79-53d2-9425-110db70bc66d
-- title:
--   Germ Jet Point Composition Statement
-- statement:
--   Definitions and structural lemmas for Germ Jet Point Composition Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GermJetPointCompositionStatement.lean

import Mathlib
import Definitions.hex_b1.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermJetPointComposition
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


