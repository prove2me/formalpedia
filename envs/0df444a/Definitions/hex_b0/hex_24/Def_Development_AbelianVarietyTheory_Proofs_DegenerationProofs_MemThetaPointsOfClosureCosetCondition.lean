-- Prove2me | Definitions.hex_b0.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemThetaPointsOfClosureCosetCondition
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemThetaPointsOfClosureCosetCondition
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T11:49:03.011313+00:00
-- url     : https://prove2.me/theorems/b0240cbe-133d-5e1b-beed-5df1200db23f
-- title:
--   Mem Theta Points Of Closure Coset Condition
-- statement:
--   Definitions and structural lemmas for Mem Theta Points Of Closure Coset Condition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/MemThetaPointsOfClosureCosetCondition.lean

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_8b.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTraitSpecialisationOfMemClosureThetaPointsStatement
import Definitions.hex_68.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFullObjectOfThetaPointInAlgClosedSubfieldStatement
import Definitions.hex_2d.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsProperOfThetaUnitInEveryCosetStatement
import Definitions.hex_96.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSpecialisationWithThetaPointStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
namespace GlobalTheory.Ex.ClosurePoint
end GlobalTheory.Ex.ClosurePoint


