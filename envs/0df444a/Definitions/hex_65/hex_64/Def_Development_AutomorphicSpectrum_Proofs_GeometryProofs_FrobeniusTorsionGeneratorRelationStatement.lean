-- Prove2me | Definitions.hex_65.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrobeniusTorsionGeneratorRelationStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrobeniusTorsionGeneratorRelationStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T10:15:06.940207+00:00
-- url     : https://prove2.me/theorems/6564f788-8c02-5988-88c2-f198d8106fdc
-- title:
--   Frobenius Torsion Generator Relation Statement
-- statement:
--   Definitions and structural lemmas for Frobenius Torsion Generator Relation Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FrobeniusTorsionGeneratorRelationStatement.lean

import Mathlib
import Definitions.hex_34.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrobeniusTorsionGeneratorRelation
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


