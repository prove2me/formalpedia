-- Prove2me | Definitions.hex_3f.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorLieConditionIdentityOfHodgeSummandStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorLieConditionIdentityOfHodgeSummandStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T00:54:17.376618+00:00
-- url     : https://prove2.me/theorems/3f0a553a-5da3-5c69-b5e9-622f70b9a3e9
-- title:
--   Harris Taylor Lie Condition Identity Of Hodge Summand Statement
-- statement:
--   Definitions and structural lemmas for Harris Taylor Lie Condition Identity Of Hodge Summand Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorLieConditionIdentityOfHodgeSummandStatement.lean

import Mathlib
import Definitions.hex_6e.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorLieConditionIdentityOfHodgeSummand
import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_b6.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InfUniv
import Definitions.hex_28.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupObjectLiftDividedPowers
import Definitions.hex_f0.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieRankAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham


