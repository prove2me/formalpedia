-- Prove2me | Definitions.hex_93.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PelUniformisedGeometricFree
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_PelUniformisedGeometricFree
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T10:08:18.048769+00:00
-- url     : https://prove2.me/theorems/938d4e5f-01e6-5056-96c2-d8c9ec171bfa
-- title:
--   Pel Uniformised Geometric Free
-- statement:
--   Definitions and structural lemmas for Pel Uniformised Geometric Free, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PelUniformisedGeometricFree.lean

import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ToFirst
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_81.hex_8a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CgUnif
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.CompanionTheory.Ar.Unif
end GlobalTheory.CompanionTheory.Ar.Unif


