-- Prove2me | Definitions.hex_6f.hex_60.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermSystemHeightFreeStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermSystemHeightFreeStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T06:55:52.778583+00:00
-- url     : https://prove2.me/theorems/6f60b466-2793-57db-aced-0c9d71559dae
-- title:
--   Germ System Height Free Statement
-- statement:
--   Definitions and structural lemmas for Germ System Height Free Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GermSystemHeightFreeStatement.lean

import Mathlib
import Definitions.hex_91.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermSystemHeightFree
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


