-- Prove2me | Definitions.hex_91.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DeltaExpansionRestrictionStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_DeltaExpansionRestrictionStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T10:17:43.292785+00:00
-- url     : https://prove2.me/theorems/91a91797-8e2e-57c7-a9b0-4c2898ceb48f
-- title:
--   Delta Expansion Restriction Statement
-- statement:
--   Definitions and structural lemmas for Delta Expansion Restriction Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DeltaExpansionRestrictionStatement.lean

import Mathlib
import Definitions.hex_42.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DeltaExpansionRestriction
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


