-- Prove2me | Definitions.hex_3c.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDegenerationDataValuesUltrametricStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDegenerationDataValuesUltrametricStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T09:08:32.248629+00:00
-- url     : https://prove2.me/theorems/3cb6d20f-9733-51d2-a395-8a6c5aa5bf95
-- title:
--   Exists Degeneration Data Values Ultrametric Statement
-- statement:
--   Definitions and structural lemmas for Exists Degeneration Data Values Ultrametric Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDegenerationDataValuesUltrametricStatement.lean

import Mathlib
import Definitions.hex_37.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDegenerationDataValuesUltrametric
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.KeyEven
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical


