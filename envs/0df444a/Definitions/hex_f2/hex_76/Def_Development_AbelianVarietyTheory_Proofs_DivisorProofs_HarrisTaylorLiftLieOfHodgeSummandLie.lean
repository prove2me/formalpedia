-- Prove2me | Definitions.hex_f2.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorLiftLieOfHodgeSummandLie
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorLiftLieOfHodgeSummandLie
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T01:13:50.948494+00:00
-- url     : https://prove2.me/theorems/f276938f-cd2a-550b-95a7-c8c9982c1dc9
-- title:
--   Harris Taylor Lift Lie Of Hodge Summand Lie
-- statement:
--   Definitions and structural lemmas for Harris Taylor Lift Lie Of Hodge Summand Lie, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorLiftLieOfHodgeSummandLie.lean

import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_b6.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InfUniv
import Definitions.hex_28.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupObjectLiftDividedPowers
import Definitions.hex_f0.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieRankAt
import Definitions.hex_3f.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorLieConditionIdentityOfHodgeSummandStatement
import Definitions.hex_0f.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorLieSpreadFromIdentityPointStatement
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
namespace GlobalTheory.HTDefLift
end GlobalTheory.HTDefLift


