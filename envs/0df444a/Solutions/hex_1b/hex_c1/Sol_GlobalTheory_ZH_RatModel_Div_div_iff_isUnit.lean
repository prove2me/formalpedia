-- Prove2me | solution 1 for GlobalTheory.ZH.RatModel.Div.div_iff_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:00:27.340726+00:00
-- url     : https://prove2.me/submissions/0a991168-df14-494c-8224-10f5a802ad7f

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
namespace Div
theorem _root_.solution {J : Type} {t : J → Ω} {i : J} {z : M.Z} (h : M.Div t i z) (k : J) :
    M.Div t k z ↔ IsUnit (⟨t k / t i, h.2 k⟩ : M.O z) := by
  rw [isUnit_O_iff]
  show (t k ≠ 0 ∧ ∀ j, t j / t k ∈ M.O z) ↔ t k / t i ≠ 0 ∧ (t k / t i)⁻¹ ∈ M.O z
  have hi := h.1
  constructor
  · rintro ⟨hk, hk'⟩
    refine ⟨div_ne_zero hk hi, ?_⟩
    rw [inv_div]
    exact hk' i
  · rintro ⟨h0, hinv⟩
    have hk : t k ≠ 0 := fun hk => h0 (by rw [hk, zero_div])
    refine ⟨hk, fun j => ?_⟩
    have e : t j / t k = t j / t i * (t k / t i)⁻¹ := by
      rw [inv_div, div_mul_div_comm, mul_comm (t i) (t k), mul_div_mul_right _ _ hi]
    rw [e]
    exact Subalgebra.mul_mem _ (h.2 j) hinv
end Div
end GlobalTheory.ZH.RatModel
