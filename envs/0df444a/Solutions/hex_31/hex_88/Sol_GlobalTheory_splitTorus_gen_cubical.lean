-- Prove2me | solution 1 for GlobalTheory.splitTorus_gen_cubical
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:58:15.183177+00:00
-- url     : https://prove2.me/submissions/ffb989db-d882-40f4-97a8-68e742dc9ca5

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ce.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_OpensRangeChartYSupOpensRangeChartZ
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_6f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitTorusPointsMulEquiv
import Definitions.hex_98.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SplitTorusGenCubical
import Theorems.hex_18.hex_9e.Thm_GlobalTheory_TorusCube_unit_eq_one
import Theorems.hex_07.hex_9d.Thm_GlobalTheory_TorusCube_HasVal_inv
import Theorems.hex_97.hex_e1.Thm_GlobalTheory_TorusCube_exists_ratio
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_0d.hex_27.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_face__8d4277abb339
import Theorems.hex_d0.hex_5f.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_face__944b82dcaa95
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV
import Theorems.hex_e0.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Rosenlicht_over_appTop_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open TorusCube Geo.Tor
namespace GlobalTheory
theorem _root_.solution :
    ∀ (k : Type) [Field k] (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (G : Over (Spec (CommRingCat.of k))) [GrpObj G] [IsCommMonObj G] (i : splitTorus (Spec (CommRingCat.of k)) X ≅ G), IsMonHom i.hom → ∀ (L : RigLB G) (c : CubicalStr G L) (θ : LB.Gen (L.L.pull (𝟙 G.left))), θ.IsGen → ∀ (T : Over (Spec (CommRingCat.of k))) (x y u : T ⟶ G) (z : T.left) (J : (T.left ⟶ G.left) → L.L.ι), Geo.Tor.Good L.L z J → let v : (T ⟶ G) → (T.left.presheaf.stalk z)ˣ := fun a => Geo.Tor.val (L := L.L) (φ := fun _ : PUnit => 𝟙 G.left) (ε := fun _ => 1) θ a.left z J; v (x * y * u) * v x * v y * v u = Geo.Tor.cubV c z J x y u * v (x * y) * v (x * u) * v (y * u) * v 1 := by
  intro k _ X _ _ _ G _ _ i hi L c θ hθ T x y u z J hJ v
  obtain ⟨w, hw⟩ := exists_ratio L c θ hθ
  have hT : TwoUniqueSums (X × X × X) := inferInstance
  let m := i.hom ⊗ₘ i.hom ⊗ₘ i.hom
  have hm : ∀ (Z : Over (Spec (CommRingCat.of k))) (a b d : Z ⟶ splitTorus (Spec (.of k)) X),
      (lift a (lift b d)).left.appTop.hom (m.left.appTop.hom w.val) =
        (lift (a ≫ i.hom) (lift (b ≫ i.hom) (d ≫ i.hom))).left.appTop.hom w.val := by
    intro Z a b d
    rw [Rosenlicht.over_appTop_comp]
    simp [m]
  have face : ∀ (Z : Over (Spec (CommRingCat.of k))) (a b d : Z ⟶ G),
      (a = 1 ∨ b = 1 ∨ d = 1) → (lift a (lift b d)).left.appTop.hom w.val = 1 := by
    intro Z a b d h
    refine fn_ext fun q _ => ?_
    choose I hI using fun χ : Z.left ⟶ G.left => exists_chart L.isLB (χ q)
    have C := isCub_cubV c (show Good L.L q I from hI)
    rw [← hw Z a b d q I hI (fun a => val (L := L.L) (φ := fun _ : PUnit => 𝟙 G.left)
      (ε := fun _ => 1) θ a.left q I) (fun _ => rfl), gs_eq _ q ⊤ trivial, map_one, map_one,
      Units.val_eq_one, mul_inv_eq_one]
    rcases h with rfl | rfl | rfl
    · rw [C.face]; simp only [_root_.one_mul, _root_.mul_one]; ac_rfl
    · rw [C.face₂]; simp only [_root_.one_mul, _root_.mul_one]; ac_rfl
    · rw [C.face₃]; simp only [_root_.one_mul, _root_.mul_one]
  have key := unit_eq_one k X (m.left.appTop.hom w.val) (w.isUnit.map _)
    (by rw [hm]; exact face _ _ _ _ (Or.inr (Or.inl (MonObj.one_comp _))))
    (by rw [hm]; exact face _ _ _ _ (Or.inl (MonObj.one_comp _)))
    (by rw [hm]; exact face _ _ _ _ (Or.inl (MonObj.one_comp _)))
    T (x ≫ i.inv) (y ≫ i.inv) (u ≫ i.inv)
  rw [hm] at key
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at key
  have := hw T x y u z J hJ v (fun _ => rfl)
  rw [key, gs_eq _ z ⊤ trivial, map_one, map_one, Units.val_eq_one, mul_inv_eq_one] at this
  exact this
end GlobalTheory
