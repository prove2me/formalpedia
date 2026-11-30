-- Prove2me | solution 1 for GlobalTheory.ArcBaseChange.valR_spMap_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:23:01.550518+00:00
-- url     : https://prove2.me/submissions/05074b80-85f1-415e-b418-d8255d0b1e9e

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_4f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FormalThetaSumShiftPeriodDiv
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_40.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsArcGenericFibrePointsBaseChange
import Theorems.hex_0f.hex_f0.Thm_GlobalTheory_ArcBaseChange_le_spMap_iff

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
open GlobalTheory GlobalTheory.ArcBaseChange
open GlobalTheory.FieldBaseChange GlobalTheory.Points
variable {K F : Type} [Field K] [Field F] {X Y Y' Z : Scheme.{0}}
namespace GlobalTheory.ArcBaseChange
theorem _root_.solution (f : K →+* F) (x : Sp K ⟶ X) (U : X.Opens) (a : Γ(X, U)) :
    valR (spMap f ≫ x) U a = f (valR x U a) := by
  by_cases h : ⊤ ≤ x ⁻¹ᵁ U
  · exact valR_spMap_comp f x U h a
  · rw [valR, valR, dif_neg h, dif_neg (mt (le_spMap_iff f x U).1 h), map_zero]
end GlobalTheory.ArcBaseChange
