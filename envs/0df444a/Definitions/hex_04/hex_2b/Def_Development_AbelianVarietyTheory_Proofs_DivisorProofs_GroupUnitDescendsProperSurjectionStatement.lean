-- Prove2me | Definitions.hex_04.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupUnitDescendsProperSurjectionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupUnitDescendsProperSurjectionStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:36:18.429148+00:00
-- url     : https://prove2.me/theorems/042bdce3-01fd-58c7-a148-8177eae4c628
-- title:
--   Group Unit Descends Proper Surjection Statement
-- statement:
--   Definitions and structural lemmas for Group Unit Descends Proper Surjection Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GroupUnitDescendsProperSurjectionStatement.lean

import Mathlib
import Definitions.hex_e3.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupUnitDescendsProperSurjection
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


