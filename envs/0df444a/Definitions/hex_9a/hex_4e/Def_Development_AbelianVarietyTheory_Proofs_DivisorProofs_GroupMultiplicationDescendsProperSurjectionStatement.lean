-- Prove2me | Definitions.hex_9a.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupMultiplicationDescendsProperSurjectionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupMultiplicationDescendsProperSurjectionStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:35:00.878592+00:00
-- url     : https://prove2.me/theorems/9a4e43f4-3cc7-5db5-b32d-b2ed16f9d6ab
-- title:
--   Group Multiplication Descends Proper Surjection Statement
-- statement:
--   Definitions and structural lemmas for Group Multiplication Descends Proper Surjection Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GroupMultiplicationDescendsProperSurjectionStatement.lean

import Mathlib
import Definitions.hex_94.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupMultiplicationDescendsProperSurjection
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_dd.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescentOfEqualisedProperCoverNormalStatement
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


