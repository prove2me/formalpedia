-- Prove2me | Definitions.hex_cb.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ObjMapCompStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_ObjMapCompStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T09:00:54.031744+00:00
-- url     : https://prove2.me/theorems/cbb34c86-7ad6-50ff-9b70-12940e232d15
-- title:
--   Obj Map Comp Statement
-- statement:
--   Definitions and structural lemmas for Obj Map Comp Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ObjMapCompStatement.lean

import Mathlib
import Definitions.hex_62.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ObjMapComp
import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar


