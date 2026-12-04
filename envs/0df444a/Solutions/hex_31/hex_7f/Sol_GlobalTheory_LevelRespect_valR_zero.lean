-- Prove2me | solution 1 for GlobalTheory.LevelRespect.valR_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:44:32.915469+00:00
-- url     : https://prove2.me/submissions/dbc03d42-c07a-4621-b416-b333525c6872

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c4.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IdealPart
import Definitions.hex_b5.hex_87.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOfSameRatios
import Definitions.hex_a9.hex_44.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsFptsPull
import Definitions.hex_54.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RepTransport
import Definitions.hex_f0.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TripleIsoRespectsLevelRatioPoints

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
open GlobalTheory GlobalTheory.LevelRespect
open GlobalTheory.FibrePull
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)]
namespace GlobalTheory.LevelRespect
theorem _root_.solution {A : Type} [CommRing A] {X : Scheme.{0}} (x : Sp A ⟶ X) (U : X.Opens) : valR x U 0 = 0 := by
  unfold valR
  split_ifs
  · rw [map_zero, map_zero]
  · rfl
end GlobalTheory.LevelRespect
