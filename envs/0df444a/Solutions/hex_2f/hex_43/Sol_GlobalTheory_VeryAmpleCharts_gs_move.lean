-- Prove2me | solution 1 for GlobalTheory.VeryAmpleCharts.gs_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:25:27.574089+00:00
-- url     : https://prove2.me/submissions/69f5ca29-1fbe-4373-a0b1-4a30b41d3e60

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_AppLESurjective
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Complex Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped BigOperators Real
open GlobalTheory GlobalTheory.VeryAmpleCharts
variable {X Y : Scheme.{0}} (L : LB X) (N : ℕ) {u : Y ⟶ X} {ψ : X ⟶ Y} (hψ : ψ ≫ u = 𝟙 X)
namespace GlobalTheory.VeryAmpleCharts
theorem _root_.solution (s : (tens L N u).Sec) (J : PUnit → L.ι) (y : X) (hy : y ∈ (lbPow L N).U J) :
    gs (𝟙 X) y _ ((move L N hψ s).f J) = gs ψ y _ (s.f (fun _ => J PUnit.unit)) :=
  (gs_appLE ψ _ _ _ (𝟙 X) y hy _).trans (by rw [Category.id_comp])
end GlobalTheory.VeryAmpleCharts
