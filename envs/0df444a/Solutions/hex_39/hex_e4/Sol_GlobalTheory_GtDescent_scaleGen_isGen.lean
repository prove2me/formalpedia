-- Prove2me | solution 1 for GlobalTheory.GtDescent.scaleGen_isGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:16:45.80693+00:00
-- url     : https://prove2.me/submissions/e041b505-f204-45b1-82a9-fe1a8662d706

import Mathlib
import Definitions.hex_79.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThickenedPointToTorusExtensionGenerator
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_c1.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsAdicCompleteOfNe
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_46.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_of_gm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GtDescent
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {X Y Y' Z : Scheme.{0}} {L : LB X} {K K' : Type} [Fintype K] [Fintype K']
namespace GlobalTheory.GtDescent
theorem _root_.solution {M : LB X} {φ : K → (Y ⟶ X)} {ε : K → ℤ} (t : LB.Gen (LB.LinComb M φ ε))
    (ht : t.IsGen) (c : Γ(Y, ⊤)ˣ) : (scaleGen t c).IsGen :=
  isGen_of_gm _ fun y j j' hj hj' => by
    have e1 : gm (𝟙 Y) y (LB.wchart M φ j) ((scaleGen t c).s j) =
        gm (𝟙 Y) y ⊤ c * gm (𝟙 Y) y (LB.wchart M φ j) (t.s j) :=
      (map_mul _ _ _).trans (congrArg₂ (· * ·) (gm_res _ y le_top hj c) rfl)
    have e2 : gm (𝟙 Y) y (LB.wchart M φ j') ((scaleGen t c).s j') =
        gm (𝟙 Y) y ⊤ c * gm (𝟙 Y) y (LB.wchart M φ j') (t.s j') :=
      (map_mul _ _ _).trans (congrArg₂ (· * ·) (gm_res _ y le_top hj' c) rfl)
    rw [e1, e2, gen_trans ht (𝟙 Y) y hj hj']
    exact mul_left_comm _ _ _
end GlobalTheory.GtDescent
