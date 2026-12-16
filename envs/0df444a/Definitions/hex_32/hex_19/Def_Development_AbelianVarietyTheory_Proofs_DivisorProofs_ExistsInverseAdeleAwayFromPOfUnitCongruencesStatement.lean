-- Prove2me | Definitions.hex_32.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInverseAdeleAwayFromPOfUnitCongruencesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInverseAdeleAwayFromPOfUnitCongruencesStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T07:44:08.163629+00:00
-- url     : https://prove2.me/theorems/321921d4-aa5a-5ea0-8f2e-d3ef86bb88f6
-- title:
--   Exists Inverse Adele Away From POf Unit Congruences Statement
-- statement:
--   Definitions and structural lemmas for Exists Inverse Adele Away From POf Unit Congruences Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInverseAdeleAwayFromPOfUnitCongruencesStatement.lean

import Mathlib
import Definitions.hex_3f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInverseAdeleAwayFromPOfUnitCongruences
import Definitions.hex_60.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDivPlace
import Definitions.hex_c9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowEqPowOfModEqSim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.PDivGroup GlobalTheory.Dieu GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.LKGeo GlobalTheory.LKRes
open ReciprocityTheory.DiscreteGroups.LocalClassField
open scoped TensorProduct
open scoped TensorProduct


