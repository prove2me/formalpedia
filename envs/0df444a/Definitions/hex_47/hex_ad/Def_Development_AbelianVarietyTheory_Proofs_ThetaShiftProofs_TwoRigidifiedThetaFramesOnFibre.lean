-- Prove2me | Definitions.hex_47.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TwoRigidifiedThetaFramesOnFibre
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TwoRigidifiedThetaFramesOnFibre
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T08:16:20.434162+00:00
-- url     : https://prove2.me/theorems/47adbebe-25ef-559e-9ebd-befcc97f6079
-- title:
--   Two Rigidified Theta Frames On Fibre
-- statement:
--   Definitions and structural lemmas for Two Rigidified Theta Frames On Fibre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TwoRigidifiedThetaFramesOnFibre.lean

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c4.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IdealPart
import Definitions.hex_cc.hex_85.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsValuesLineFibre
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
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
namespace GlobalTheory.TwoFrames
end GlobalTheory.TwoFrames


