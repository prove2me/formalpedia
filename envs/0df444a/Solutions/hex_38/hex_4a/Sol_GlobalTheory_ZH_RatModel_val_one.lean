-- Prove2me | solution 1 for GlobalTheory.ZH.RatModel.val_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T10:59:59.650101+00:00
-- url     : https://prove2.me/submissions/dc1a81a1-2483-4478-8fa2-1af6e60515e3

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Theorems.hex_84.hex_68.Thm_GlobalTheory_Points_valF_eq_valR
import Theorems.hex_e6.hex_66.Thm_GlobalTheory_Points_valR_one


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
variable {y : Sp K ⟶ M.Z} {z : M.Z}
namespace GlobalTheory.ZH.RatModel
theorem _root_.solution (y : Sp K ⟶ M.Z) : M.val y 1 = 1 := by
  have h1 : valF M.pt ⊤ (1 : Γ(M.Z, ⊤)) = 1 := by
    rw [valF_eq_valR]
    exact valR_one _ _ (le_preimage_top _)
  rw [val_eq (U := ⊤) (fun _ _ => trivial) h1, valF_eq_valR]
  exact valR_one _ _ (le_preimage_top _)
end GlobalTheory.ZH.RatModel
