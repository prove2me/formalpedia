-- Prove2me | solution 1 for GlobalTheory.ZH.RatModel.IsHom.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:04:51.730001+00:00
-- url     : https://prove2.me/submissions/28ed7291-5ff5-4afa-a9b7-bfc8dadf7c94

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Theorems.hex_75.hex_1f.Thm_GlobalTheory_ZH_RatModel_IsHom_inducedModelMorphism_comp_structureMap
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans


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
variable (M)
variable {M}
variable {Ω' : Type} [Field Ω'] [Algebra o Ω'] {M' : RatModel o Ω'} {φ : Ω →ₐ[o] Ω'} {f : M'.Z ⟶ M.Z}
namespace GlobalTheory.ZH.RatModel
namespace IsHom
theorem _root_.solution {g : M'.Z ⟶ M.Z} (hf : M.IsHom M' φ f) (hg : M.IsHom M' φ g) : f = g := by
  have hf' : M'.pt ≫ f = spMap φ.toRingHom ≫ M.pt := hf
  have hg' : M'.pt ≫ g = spMap φ.toRingHom ≫ M.pt := hg
  have := M.sep
  exact ext_of_isDominant_of_isSeparated M.s (by rw [hf.inducedModelMorphism_comp_structureMap, hg.inducedModelMorphism_comp_structureMap]) M'.pt (hf'.trans hg'.symm)
end IsHom
end GlobalTheory.ZH.RatModel
