-- Prove2me | solution 1 for GlobalTheory.ZH.RatModel.div_mul_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:38:16.931569+00:00
-- url     : https://prove2.me/submissions/ee14012e-76a9-4930-8ce6-25f7aaae3e7d

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap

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
namespace GlobalTheory.ZH.RatModel
theorem _root_.solution {J : Type} {t : J → Ω} {i : J} {z : M.Z} {c : Ω} (hc : c ≠ 0) :
    M.Div (fun j => c * t j) i z ↔ M.Div t i z := by
  simp only [Div]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨right_ne_zero_of_mul h1, fun j => ?_⟩
    rw [← mul_div_mul_left (t j) (t i) hc]
    exact h2 j
  · rintro ⟨h1, h2⟩
    refine ⟨mul_ne_zero hc h1, fun j => ?_⟩
    rw [mul_div_mul_left (t j) (t i) hc]
    exact h2 j
end GlobalTheory.ZH.RatModel
