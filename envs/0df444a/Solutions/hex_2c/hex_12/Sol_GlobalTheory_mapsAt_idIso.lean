-- Prove2me | solution 1 for GlobalTheory.mapsAt_idIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:04:24.692835+00:00
-- url     : https://prove2.me/submissions/2518188c-29e9-4fa6-b1a0-c1c388ec2d58

import Mathlib
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_36.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_LcgLinCombEqProd
import Definitions.hex_a0.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_WchartCompLePull
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext
import Theorems.hex_3f.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_unit_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory
theorem _root_.solution {X X' Y : Scheme.{0}} (L : LB X) {J : Type} [Fintype J]
    (F : J → (X' ⟶ X)) (q : Y ⟶ X') (a : LB.Gen ((LB.LinComb L F (fun _ => 1)).pull q))
    (ha : a.IsGen) :
    GeneratorPullback.MapsAt L (LB.LinComb L F (fun _ => 1)) F (CubePf.idIsoL _) q 1 a (genOfPullBox L F q a) := by
  intro jN jL
  refine unit_ext fun y hy => ?_
  have h1 : (𝟙 Y : Y ⟶ Y) y ∈ LB.wchart L (fun i => q ≫ F i) jN :=
    GeneratorPullback.mapsAt_le_b L _ F q jN jL hy
  have h2 : (𝟙 Y : Y ⟶ Y) y ∈
      LB.wchart (LB.LinComb L F (fun _ => 1)) (fun _ : PUnit => q) (fun _ => jL) :=
    GeneratorPullback.mapsAt_le_a L _ F q jN jL hy
  have key := gen_trans ha (𝟙 Y) y (wchart_comp_le_pull L F q jN h1) h2
  refine ((gm_res _ y _ hy _).trans (gm_res _ y _ h1 _)).trans (key.trans (Eq.symm ?_))
  refine (map_mul _ _ _).trans (congrArg₂ (· * ·) ?_ (gm_res _ y _ hy _))
  unfold trF
  rw [Fintype.prod_unique]
  exact (map_zpow _ _ _).trans (congrArg (· ^ (1 : ℤ)) (gm_pull (𝟙 Y) q y _ hy _))
end GlobalTheory
