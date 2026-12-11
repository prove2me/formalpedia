-- Prove2me | Definitions.hex_16.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubicalStructureOfPushedPointValuesCubeFunctionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubicalStructureOfPushedPointValuesCubeFunctionStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T19:02:43.060105+00:00
-- url     : https://prove2.me/theorems/168cfdb2-682b-52b8-bb93-d644b06bca3d
-- title:
--   Cubical Structure Of Pushed Point Values Cube Function Statement
-- statement:
--   Definitions and structural lemmas for Cubical Structure Of Pushed Point Values Cube Function Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CubicalStructureOfPushedPointValuesCubeFunctionStatement.lean

import Mathlib
import Definitions.hex_44.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubicalStructureOfPushedPointValuesCubeFunction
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


