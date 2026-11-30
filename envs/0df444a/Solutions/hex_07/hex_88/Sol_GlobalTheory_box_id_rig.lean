-- Prove2me | solution 1 for GlobalTheory.box_id_rig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:35:01.644769+00:00
-- url     : https://prove2.me/submissions/08b0e455-4507-4905-aea0-1861ff00e453

import Mathlib
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_36.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_LcgLinCombEqProd
import Definitions.hex_a0.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_WchartCompLePull
import Theorems.hex_2c.hex_12.Thm_GlobalTheory_mapsAt_idIso
import Theorems.hex_d2.hex_f3.Thm_GlobalTheory_boxIsLB
import Theorems.hex_dc.hex_b6.Thm_GlobalTheory_boxRigIsGen
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext
import Theorems.hex_0d.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_idIsoL_isGen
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
theorem _root_.solution : ∀ (S : Scheme.{0}) (G' G : Over S) [GrpObj G'] [IsCommMonObj G'] [GrpObj G] [IsCommMonObj G] (j : ℕ) (p : IsPowGrp G' G j) (L : LB G.left), L.IsLB → ∀ r : LB.Gen (L.pull (eSec G)), r.IsGen → ∃ w : LB.Iso (boxLB L p.pr) (boxLB L p.pr), w.IsGen ∧ (∃ b : LB.Gen (LB.LinComb L (K := Fin j) (fun i => eSec G' ≫ (p.pr i).left) (fun _ => 1)), GeneratorPullback.MapsAt L (boxLB L p.pr) (fun i => (p.pr i).left) w (eSec G') 1 (boxRig p L r) b ∧ LB.Gen.Corr L _ _ _ _ b (GeneratorPullback.finProdGen L (J := Fin j) (fun _ _ => eSec G) (fun _ _ => 1) (fun _ => r))) ∧ ∀ (K : Type) [Fintype K] (Y : Scheme.{0}) (φ : K → (Y ⟶ G'.left)) (ε : K → ℤ) (t : LB.Gen (LB.LinComb (boxLB L p.pr) φ ε)), t.IsGen → LB.Gen.Maps (LB.linCombIso w φ ε) t t := by
  intro S G' G _ _ _ _ j p L hL r hr
  refine ⟨CubePf.idIsoL _, CubePf.idIsoL_isGen (boxIsLB S G' G j p L hL),
    ⟨genOfPullBox L _ (eSec G') (boxRig p L r),
      mapsAt_idIso L _ _ _ (boxRigIsGen S G' G j p L r hL hr), ?_⟩,
    fun K _ Y φ ε t ht q => ht q.1 q.2⟩
  have he : ∀ i, eSec G' ≫ (p.pr i).left = eSec G := fun i => by
    letI := p.hom i
    exact (CubeMap.ofHom (p.pr i)).e_comm.trans (Category.id_comp _)
  intro a a' _ _ c
  refine unit_ext fun y hy => ?_
  have ha : ∀ i, a i = a' (i, PUnit.unit) := fun i => c i (i, PUnit.unit) (he i)
  refine ((gm_res _ y _ hy _).trans (gm_res _ y _ hy.1 _)).trans
    (Eq.trans ?_ (gm_res _ y _ hy _).symm)
  refine (map_prod (gm (𝟙 _) y (LB.wchart (boxLB L p.pr) (fun _ : PUnit => eSec G') (fun _ => a)))
    _ (Finset.univ : Finset (Fin j))).trans (Eq.trans ?_ (map_prod (gm (𝟙 _) y
      (LB.wchart L (fun _ : Fin j × PUnit => eSec G) a')) _ (Finset.univ : Finset (Fin j))).symm)
  refine Finset.prod_congr rfl fun i _ => ?_
  have m1 := wchart_comp_le_pull L (fun i => (p.pr i).left) (eSec G') a hy.1
  have m2 := GeneratorPullback.box_le L (fun i => (p.pr i).left) (fun _ : PUnit => eSec G') (fun _ => a) i m1
  have m3 := rigPull_le (p.pr i).left (𝟙 _) ((he i).trans (Category.id_comp _).symm) L _ m2
  refine (gm_res _ y _ m1 _).trans ((gm_res _ y _ m2 _).trans
    ((gm_pull (𝟙 _) (𝟙 _) y _ m3 _).trans (Eq.trans ?_ (gm_res _ y _ hy.2 _).symm)))
  rw [Category.id_comp]
  have e : (fun _ : PUnit => a i) = fun k => a' (i, k) := funext fun _ => ha i
  exact congrArg (fun z => gm (𝟙 _) y (LB.wchart L (fun _ : PUnit => eSec G) z) (r.s z)) e
end GlobalTheory
