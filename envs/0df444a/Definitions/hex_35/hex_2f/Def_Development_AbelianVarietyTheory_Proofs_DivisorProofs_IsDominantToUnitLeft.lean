-- Prove2me | Definitions.hex_35.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDominantToUnitLeft
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDominantToUnitLeft
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T16:56:28.533983+00:00
-- url     : https://prove2.me/theorems/352fc4d1-a9c1-5cc6-ae82-78eddaa2f239
-- title:
--   Is Dominant To Unit Left
-- statement:
--   Definitions and structural lemmas for Is Dominant To Unit Left, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsDominantToUnitLeft.lean

import Mathlib
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_36.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnivIdentity
import Definitions.hex_4b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsNsmulIffEq
import Definitions.hex_2e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFrameRatio
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_8c.hex_dd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_GtPtsVal
import Definitions.hex_9d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValuationThetaRatioEqBilinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
open GlobalTheory.UT
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.Poinc.Sep.Frames
end GlobalTheory.Poinc.Sep.Frames
namespace GlobalTheory.Poinc.Sep.Frames
variable {V : Type} [CommRing V] [IsDomain V] {D : DegPre V}
end GlobalTheory.Poinc.Sep.Frames
namespace GlobalTheory.Poinc.Sep.Frames
variable {V : Type} [CommRing V] [IsDomain V] {D : DegPre V}
end GlobalTheory.Poinc.Sep.Frames
namespace GlobalTheory.Poinc.Sep.Frames
open GlobalTheory.UT.CoefBasic
variable {V : Type} [CommRing V] [IsDomain V] {D : DegPre V}
end GlobalTheory.Poinc.Sep.Frames
namespace GlobalTheory.Poinc.Sep.Frames
open GlobalTheory.UT.CoefBasic GlobalTheory.TorusExt
variable {V : Type} [CommRing V] [IsDomain V] {D : DegPre V}
attribute [local instance] GlobalTheory.TorusExt.gtGroup
end GlobalTheory.Poinc.Sep.Frames
namespace GlobalTheory.Poinc.Sep.Frames
open GlobalTheory.UT.CoefBasic GlobalTheory.TorusExt
variable {V : Type} [CommRing V] [IsDomain V] {D : DegPre V}
attribute [local instance] GlobalTheory.TorusExt.gtGroup
end GlobalTheory.Poinc.Sep.Frames
namespace GlobalTheory.Poinc.Sep.Frames
open GlobalTheory.UT.CoefBasic GlobalTheory.TorusExt
variable {V : Type} [CommRing V] [IsDomain V] {D : DegPre V}
attribute [local instance] GlobalTheory.TorusExt.gtGroup
end GlobalTheory.Poinc.Sep.Frames
namespace GlobalTheory.Poinc.Sep.Frames
variable {V : Type} [CommRing V] [IsDomain V]
end GlobalTheory.Poinc.Sep.Frames


