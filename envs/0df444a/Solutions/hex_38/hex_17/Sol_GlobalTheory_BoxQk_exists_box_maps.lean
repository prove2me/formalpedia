-- Prove2me | solution 1 for GlobalTheory.BoxQk.exists_box_maps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:01:59.374409+00:00
-- url     : https://prove2.me/submissions/6cf4e684-be9c-4a53-8c3f-b5d6aa4ca883

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_ed.hex_91.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxPullGen
import Definitions.hex_f8.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_RatioTrans
import Definitions.hex_73.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxMaps
import Theorems.hex_fe.hex_7c.Thm_GlobalTheory_BoxFamily_boxPull_val
import Theorems.hex_4e.hex_ea.Thm_GlobalTheory_BoxFamily_exists_boxPull
import Theorems.hex_9a.hex_49.Thm_GlobalTheory_BoxFamily_exists_good_at
import Theorems.hex_13.hex_c8.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_rp__e27165827f88
import Theorems.hex_05.hex_bc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gs_prod
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_22.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_genSec
import Theorems.hex_94.hex_33.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.BoxQk
open GlobalTheory.BoxFamily
variable {X X' Y Y' : Scheme.{0}} {M : LB X} {M' : LB X'} {j : ℕ} {pr : Fin j → (X' ⟶ X)}
namespace GlobalTheory.BoxQk
theorem _root_.solution (w : LB.Iso M' (LB.LinComb M pr (fun _ => 1))) (hw : w.IsGen) (hM : M.IsLB) (hM' : M'.IsLB)
    {K : Type} [Fintype K] {φ' : K → (Y' ⟶ X')}
    {φ : Fin j → K → (Y ⟶ X)} {ε : K → ℤ} (p : Fin j → (Y' ⟶ Y)) (hφ : ∀ i a, φ' a ≫ pr i = p i ≫ φ i a)
    (t : ∀ i, LB.Gen (LB.LinComb M (φ i) ε)) (ht : ∀ i, (t i).IsGen) :
    ∃ t' : LB.Gen (LB.LinComb M' φ' ε), t'.IsGen ∧ LB.Gen.Maps (LB.linCombIso w φ' ε) t'
      (GeneratorPullback.boxGen M pr φ' ε (fun i => GeneratorPullback.pullAlong M (pr i) (p i) (φ i) ε φ' (hφ i) (t i))) := by
  obtain ⟨s, hs⟩ := exists_boxPull w hw hM hM' p hφ (fun i => Geo.Tor.genSec (t i) (ht i))
  have hv : ∀ (y : Y') (J J'), Good M y J → Good M' y J' →
      (∏ a, om w y J J' (𝟙 Y' ≫ φ' a) ^ ε a).val * sval s (𝟙 Y') y J' = (∏ i, val (t i) (𝟙 Y' ≫ p i) y J).val :=
    fun y J J' hJ hJ' => (boxPull_val hs _ y hJ hJ').trans
      ((Finset.prod_congr rfl fun i _ => sval_genSec (t i) (ht i) _ y hJ).trans (Units.coe_prod _ _).symm)
  have hu : ∀ c, IsUnit (s.f c) := fun c => Y'.toRingedSpace.isUnit_of_isUnit_germ _ _ fun y hy => by
    obtain ⟨J', hJ', e⟩ := sval_trans hM' s y c hy
    obtain ⟨J, hJ⟩ := exists_good_at hM y
    have h₁ : IsUnit (sval s (𝟙 Y') y J') :=
      isUnit_of_mul_isUnit_right ((hv y J J' hJ hJ').symm ▸ Units.isUnit _)
    exact (congrArg IsUnit ((gs_eq (𝟙 Y') y (LB.wchart M' φ' c) hy _).symm.trans e)).mpr
      ((Units.isUnit _).mul h₁)
  refine ⟨⟨fun c => (hu c).unit⟩, fun a b => Units.ext (s.compat a b), ?_⟩
  rintro ⟨jN, jM⟩
  refine Units.ext (Eq.trans ?_ (hs jN jM).symm)
  refine fn_ext (V := LB.wchart (LB.LinComb M pr (fun _ => 1)) φ' jN ⊓ LB.wchart M' φ' jM) fun y hy => ?_
  refine Eq.trans ?_ (gs_prod (𝟙 Y') y _ hy _ _).symm
  refine (gs_unit (𝟙 Y') y _ hy _).trans ((congrArg Units.val ((gm_res (𝟙 Y') y inf_le_left hy _).trans
    (map_prod (gm (𝟙 Y') y (LB.wchart (LB.LinComb M pr (fun _ => 1)) φ' jN))
    (fun i => res (GeneratorPullback.box_le M pr φ' jN i)
      ((GeneratorPullback.pullAlong M (pr i) (p i) (φ i) ε φ' (hφ i) (t i)).s (fun a _ => jN a i))) Finset.univ))).trans
      ((Units.coe_prod _ _).trans (Finset.prod_congr rfl fun i _ => ?_)))
  have hle := box_le_of_comp M pr φ' (φ i) (p i) i (hφ i) jN
  refine (congrArg Units.val ((gm_res (𝟙 Y') y (GeneratorPullback.box_le M pr φ' _ i) hy.1 _).trans
    (gm_rp₁ (p i) y _ _ _ (GeneratorPullback.box_le M pr φ' _ i hy.1) _))).trans ?_
  refine Eq.trans ?_ ((gs_res (𝟙 Y') y (inf_le_left.trans hle) hy _).trans (gs_pull (𝟙 Y') (p i) y _ (hle hy.1) _)).symm
  rw [Category.id_comp]
  exact (gs_unit (p i) y _ (hle hy.1) _).symm
end GlobalTheory.BoxQk
