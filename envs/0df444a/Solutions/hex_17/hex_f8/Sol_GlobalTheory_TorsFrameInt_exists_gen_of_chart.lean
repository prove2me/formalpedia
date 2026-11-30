-- Prove2me | solution 1 for GlobalTheory.TorsFrameInt.exists_gen_of_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:32:47.787141+00:00
-- url     : https://prove2.me/submissions/3ef46a60-76b4-40da-9520-dc04a8132836

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_ad.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_GenMove
import Definitions.hex_02.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UnitThetaConstantsGenerateIntegralTorsionImports
import Definitions.hex_32.hex_22.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueGeneratorExtendDiscreteValuationRing
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_6e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionFramePowEqIntegralGenerator
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_46.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_of_gm
import Theorems.hex_bd.hex_47.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_trF_trans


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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.TorsFrameInt
variable {X H Y Z : Scheme.{0}} {L : LB X} {M : LB H} {K : Type} [Fintype K]
namespace GlobalTheory.TorsFrameInt
theorem _root_.solution (hM : M.IsLB) (φ : K → (Y ⟶ H)) (ε : K → ℤ) (j₀ : K → M.ι)
    (h : ∀ y, y ∈ LB.wchart M φ j₀) : ∃ ρ : LB.Gen (LB.LinComb M φ ε), ρ.IsGen := by
  have le : ∀ j, LB.wchart M φ j ≤ LB.wchart M φ j ⊓ LB.wchart M φ j₀ := fun j y hy => ⟨hy, h y⟩
  refine ⟨⟨fun j => res (le j) ((LB.LinComb M φ ε).g j j₀)⟩, isGen_of_gm _ fun y j j' hj hj' => ?_⟩
  exact ((gm_res _ y _ hj _).trans (gm_linComb M φ ε (𝟙 Y) y j j₀ hj (h y))).trans
    ((trF_trans hM φ ε (𝟙 Y) y hj hj' (h y)).symm.trans (congrArg _
      ((gm_res _ y _ hj' _).trans (gm_linComb M φ ε (𝟙 Y) y j' j₀ hj' (h y))).symm))
end GlobalTheory.TorsFrameInt
