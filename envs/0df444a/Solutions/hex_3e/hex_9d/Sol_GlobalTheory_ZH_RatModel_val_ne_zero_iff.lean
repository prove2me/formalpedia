-- Prove2me | solution 1 for GlobalTheory.ZH.RatModel.val_ne_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:27:49.19178+00:00
-- url     : https://prove2.me/submissions/3fe76862-9e81-4277-b84f-a6549c7f96f3

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Theorems.hex_b2.hex_ee.Thm_GlobalTheory_ZH_RatModel_isUnit_valLoc_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.ZH
open GlobalTheory.Points
attribute [instance] RatModel.integral
open GlobalTheory.ZH.RatModel
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (M : RatModel o Ω)
variable {M}
variable (M)
variable {M}
variable (M)
variable {M}
variable {K : Type} [Field K]
namespace GlobalTheory.ZH.RatModel
theorem _root_.solution {y : Sp K ⟶ M.Z} {z : M.Z} (h : Set.range y = {z}) (x : M.O z) :
    M.val y x ≠ 0 ↔ IsUnit x := by
  have hz : y (IsLocalRing.closedPoint K) = z :=
    Set.mem_singleton_iff.1 (h ▸ Set.mem_range_self (IsLocalRing.closedPoint K))
  rw [← isUnit_valLoc_iff y hz x, valLoc_eq_val, isUnit_iff_ne_zero]
end GlobalTheory.ZH.RatModel
