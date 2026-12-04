-- Prove2me | Definitions.hex_c8.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PointFamiliesEqOfValuesLevelsUniversalFamily
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PointFamiliesEqOfValuesLevelsUniversalFamily
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T11:04:21.464227+00:00
-- url     : https://prove2.me/theorems/c8742dfc-5b3c-5951-ae01-6ced2367ed74
-- title:
--   Point Families Eq Of Values Levels Universal Family
-- statement:
--   Definitions and structural lemmas for Point Families Eq Of Values Levels Universal Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/PointFamiliesEqOfValuesLevelsUniversalFamily.lean

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c4.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IdealPart
import Definitions.hex_84.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ObjMapUniqueOfIsDominant
import Definitions.hex_8b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ObjMapIdCompCancel
import Definitions.hex_12.hex_04.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRigidifiedIsoAgreeAbelianFibresStatement
import Definitions.hex_8f.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsAbelianTripleIsoOfSamePointValuesStatement
import Definitions.hex_28.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TripleIsoRespectsLevelRatioPointsStatement
import Definitions.hex_a9.hex_44.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsFptsPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
namespace GlobalTheory.FamilyUnique
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
end GlobalTheory.FamilyUnique


