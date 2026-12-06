-- Prove2me | Definitions.hex_94.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CurveFamilyFormalGerm
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_CurveFamilyFormalGerm
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T19:06:37.487259+00:00
-- url     : https://prove2.me/theorems/9419bed9-62f5-5bf2-b294-7f886e7f5899
-- title:
--   Curve Family Formal Germ
-- statement:
--   Definitions and structural lemmas for Curve Family Formal Germ, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CurveFamilyFormalGerm.lean

import Mathlib
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ToFirst
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_d2.hex_e0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FamilyEx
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


