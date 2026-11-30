-- Prove2me | Definitions.hex_d7.hex_03.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeLatticeEigenDecompositionLocalStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeLatticeEigenDecompositionLocalStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T10:21:27.647358+00:00
-- url     : https://prove2.me/theorems/d70311ad-898d-4e96-8214-1b6afbaeb58a
-- title:
--   Hodge Lattice Eigen Decomposition Local Statement
-- statement:
--   Definitions and structural lemmas for Hodge Lattice Eigen Decomposition Local Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeLatticeEigenDecompositionLocalStatement.lean

import Mathlib
import Definitions.hex_5c.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeLatticeEigenDecompositionLocal
import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_5f.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CompanionTheory.Ar.Flat.CPoint


