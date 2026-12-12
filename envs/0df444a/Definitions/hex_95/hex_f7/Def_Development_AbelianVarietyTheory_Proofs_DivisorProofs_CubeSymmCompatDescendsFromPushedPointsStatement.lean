-- Prove2me | Definitions.hex_95.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubeSymmCompatDescendsFromPushedPointsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubeSymmCompatDescendsFromPushedPointsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:36:52.869854+00:00
-- url     : https://prove2.me/theorems/95f7de38-395b-5e31-96f0-77bee3d5458d
-- title:
--   Cube Symm Compat Descends From Pushed Points Statement
-- statement:
--   Definitions and structural lemmas for Cube Symm Compat Descends From Pushed Points Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CubeSymmCompatDescendsFromPushedPointsStatement.lean

import Mathlib
import Definitions.hex_c6.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubeSymmCompatDescendsFromPushedPoints
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_3a.hex_81.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIntegralOfTorsion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum


