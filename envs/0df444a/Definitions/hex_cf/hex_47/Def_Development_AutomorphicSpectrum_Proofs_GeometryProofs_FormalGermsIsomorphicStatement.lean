-- Prove2me | Definitions.hex_cf.hex_47.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FormalGermsIsomorphicStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_FormalGermsIsomorphicStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T10:47:30.350773+00:00
-- url     : https://prove2.me/theorems/cf47a06f-7edb-5d01-bfbe-6633d678f70d
-- title:
--   Formal Germs Isomorphic Statement
-- statement:
--   Definitions and structural lemmas for Formal Germs Isomorphic Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FormalGermsIsomorphicStatement.lean

import Mathlib
import Definitions.hex_6b.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FormalGermsIsomorphic
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ToFirst
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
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


